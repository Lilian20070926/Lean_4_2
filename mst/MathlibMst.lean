import Mathlib

/-!
破圈法（cycle-breaking）求最小生成树 —— Mathlib 版本。

本文件：定义、输出是生成树、换边引理，以及最终结论
`breakCycles_isMST`：连通图的破圈法输出是最小生成树。
-/

open scoped Classical

namespace CycleBreaking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 一张图的边权和（`edgeSet` 是有限集，用 `Finset.univ` 上的 `if` 求和）。 -/
noncomputable def wsum (w : Sym2 V → ℕ) (T : SimpleGraph V) : ℕ :=
  ∑ e : Sym2 V, if e ∈ T.edgeSet then w e else 0

/-- `T` 是 `G` 的生成树。 -/
def IsST (G T : SimpleGraph V) : Prop := T ≤ G ∧ T.IsTree

/-- `T` 是 `G` 的最小生成树。 -/
def IsMST (G : SimpleGraph V) (w : Sym2 V → ℕ) (T : SimpleGraph V) : Prop :=
  IsST G T ∧ ∀ T', IsST G T' → wsum w T ≤ wsum w T'

/-- `e` 是 `H` 的非桥边里权重最大的。 -/
def IsMaxNonBridge (w : Sym2 V → ℕ) (H : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧ ¬ H.IsBridge e ∧ ∀ f ∈ H.edgeSet, ¬ H.IsBridge f → w f ≤ w e

/-- 有限边集上取极大：有非桥边 ⟹ 有最重的非桥边。 -/
theorem exists_isMaxNonBridge (w : Sym2 V → ℕ) {H : SimpleGraph V}
    (h : ∃ e ∈ H.edgeSet, ¬ H.IsBridge e) : ∃ e, IsMaxNonBridge w H e := by
  classical
  let s : Finset (Sym2 V) := Finset.univ.filter (fun e => e ∈ H.edgeSet ∧ ¬ H.IsBridge e)
  have hs : s.Nonempty := by
    obtain ⟨e, he, hnb⟩ := h
    exact ⟨e, by simp [s, he, hnb]⟩
  obtain ⟨e, hes, hmax⟩ := Finset.exists_max_image s w hs
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hes
  refine ⟨e, hes.1, hes.2, ?_⟩
  intro f hf hfnb
  exact hmax f (by simp [s, hf, hfnb])

/-- 判据等价：有非桥边 ⟺ 有最重的非桥边。 -/
theorem exists_isMaxNonBridge_iff (w : Sym2 V → ℕ) (H : SimpleGraph V) :
    (∃ e ∈ H.edgeSet, ¬ H.IsBridge e) ↔ ∃ e, IsMaxNonBridge w H e := by
  constructor
  · exact exists_isMaxNonBridge w
  · rintro ⟨e, he, hnb, _⟩
    exact ⟨e, he, hnb⟩

/-- 带燃料的破圈法：每步删掉"当前图上、非桥的、权重最大的边"。 -/
noncomputable def breakCyclesFuel (w : Sym2 V → ℕ) :
    ℕ → SimpleGraph V → SimpleGraph V
  | 0, H => H
  | k + 1, H =>
    if h : ∃ e, IsMaxNonBridge w H e then
      breakCyclesFuel w k (H.deleteEdges {Classical.choose h})
    else H

/-- 破圈法本体：燃料给足。 -/
noncomputable def breakCycles (w : Sym2 V → ℕ) (G : SimpleGraph V) : SimpleGraph V :=
  breakCyclesFuel w G.edgeSet.ncard G

/-! ## 基本性质 -/

theorem breakCyclesFuel_le (w : Sym2 V → ℕ) :
    ∀ (k : ℕ) (H : SimpleGraph V), breakCyclesFuel w k H ≤ H
  | 0, H => le_rfl
  | k + 1, H => by
    unfold breakCyclesFuel
    split
    · rename_i h
      calc breakCyclesFuel w k (H.deleteEdges {Classical.choose h})
          ≤ H.deleteEdges {Classical.choose h} := breakCyclesFuel_le w k _
        _ ≤ H := H.deleteEdges_le _
    · exact le_rfl

theorem preconnected_breakCyclesFuel (w : Sym2 V → ℕ) :
    ∀ (k : ℕ) (H : SimpleGraph V), H.Preconnected → (breakCyclesFuel w k H).Preconnected
  | 0, H, h => h
  | k + 1, H, h => by
    unfold breakCyclesFuel
    split
    · rename_i hex
      apply preconnected_breakCyclesFuel w k
      intro u v
      exact (h u v).reachable_deleteEdges_of_not_isBridge (by
        -- 被删的边不是桥
        have hspec := Classical.choose_spec hex
        exact hspec.2.1)
    · exact h

/-- 拆开一步：还有非桥边时，就是删掉选中的那条（最重的非桥边）。 -/
theorem breakCyclesFuel_step_pos {H : SimpleGraph V} {k : ℕ} {w : Sym2 V → ℕ}
    (h : ∃ e, IsMaxNonBridge w H e) :
    breakCyclesFuel w (k + 1) H =
      breakCyclesFuel w k (H.deleteEdges {Classical.choose h}) := by
  simp only [breakCyclesFuel]
  rw [dif_pos h]

theorem breakCyclesFuel_step_neg {H : SimpleGraph V} {k : ℕ} {w : Sym2 V → ℕ}
    (h : ¬ ∃ e, IsMaxNonBridge w H e) :
    breakCyclesFuel w (k + 1) H = H := by
  simp only [breakCyclesFuel]
  rw [dif_neg h]

/-- 燃料够长（≥ 当前边数）时，输出里每条边都是桥，也就是无圈。 -/
theorem breakCyclesFuel_bridge (w : Sym2 V → ℕ) :
    ∀ (k : ℕ) (H : SimpleGraph V), H.edgeSet.ncard ≤ k →
      ∀ e ∈ (breakCyclesFuel w k H).edgeSet, (breakCyclesFuel w k H).IsBridge e
  | 0, H, hk, e, he => by
      have hzero : H.edgeSet.ncard = 0 := Nat.le_zero.mp hk
      have hempty : H.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
      have he' : e ∈ H.edgeSet := he
      rw [hempty] at he'
      exact absurd he' (by simp)
  | k + 1, H, hk, e, he => by
      by_cases hex : ∃ e, IsMaxNonBridge w H e
      · rw [breakCyclesFuel_step_pos hex] at he ⊢
        have hcho : Classical.choose hex ∈ H.edgeSet := (Classical.choose_spec hex).1
        refine breakCyclesFuel_bridge w k (H.deleteEdges {Classical.choose hex}) ?_ e he
        · have hins :
              insert (Classical.choose hex) (H.edgeSet \ {Classical.choose hex}) = H.edgeSet := by
            ext x
            simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
            constructor
            · rintro (rfl | ⟨hx, _⟩)
              · exact hcho
              · exact hx
            · intro hx
              by_cases h : x = Classical.choose hex
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
          have hna : Classical.choose hex ∉ H.edgeSet \ {Classical.choose hex} := by simp
          have hcard := Set.ncard_insert_of_notMem hna (Set.toFinite _)
          rw [hins] at hcard
          rw [SimpleGraph.edgeSet_deleteEdges]
          omega
      · rw [breakCyclesFuel_step_neg hex] at he ⊢
        by_contra hnb
        exact hex ((exists_isMaxNonBridge_iff w H).mp ⟨e, he, hnb⟩)

/-- 连通性 + 无圈 ⟹ 生成树。 -/
theorem breakCycles_isTree [Nonempty V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hG : G.Connected) : (breakCycles w G).IsTree := by
  have hpre : (breakCycles w G).Preconnected :=
    preconnected_breakCyclesFuel w G.edgeSet.ncard G hG.1
  have hbridge := breakCyclesFuel_bridge w G.edgeSet.ncard G (le_refl _)
  have hacyc : (breakCycles w G).IsAcyclic :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.mpr (by intro e he; exact hbridge e he)
  exact ⟨⟨hpre⟩, hacyc⟩

/-- 连通图的 MST 存在。 -/
theorem exists_isMST [Nonempty V] {G : SimpleGraph V} {w : Sym2 V → ℕ}
    (hG : G.Connected) : ∃ T, IsMST G w T := by
  classical
  obtain ⟨T₀, hT₀le, hT₀tree⟩ := hG.exists_isTree_le
  let S : Set ℕ := {n | ∃ T ≤ G, T.IsTree ∧ wsum w T = n}
  have hne : S.Nonempty := ⟨wsum w T₀, T₀, hT₀le, hT₀tree, rfl⟩
  obtain ⟨T, hle, htree, hwT⟩ := Nat.find_spec hne
  refine ⟨T, ⟨hle, htree⟩, ?_⟩
  intro T' hT'
  have hmem : wsum w T' ∈ S := ⟨T', hT'.1, hT'.2, rfl⟩
  have hle' := Nat.find_min' hne hmem
  rw [← hwT] at hle'
  exact hle'

/-! ## 4. 换边引理的部件 -/

/-- 树 `T` 删掉边 `s(u,v)` 后，每个顶点必在 `u` 片或 `v` 片之一。 -/
theorem two_classes {T : SimpleGraph V} {u v : V} (hT : T.IsTree) (huv : T.Adj u v) :
    ∀ x, (T.deleteEdges {s(u, v)}).Reachable u x ∨ (T.deleteEdges {s(u, v)}).Reachable v x := by
  classical
  have hmem : s(u, v) ∈ T.edgeSet := by simpa using huv
  have hbr : T.IsBridge s(u, v) :=
    (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic) hmem
  have hnot : ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
    SimpleGraph.isBridge_iff.mp hbr
  have hstep : ∀ {x y : V}, T.Adj x y →
      ((T.deleteEdges {s(u, v)}).Reachable u x ∨ (T.deleteEdges {s(u, v)}).Reachable v x) →
      ((T.deleteEdges {s(u, v)}).Reachable u y ∨ (T.deleteEdges {s(u, v)}).Reachable v y) := by
    intro x y hxy hR
    by_cases h : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx] at hR
        rw [hy]
        rcases hR with hS | hD
        · exact Or.inr (SimpleGraph.Reachable.refl v)
        · exact absurd hD.symm hnot
      · rw [hx] at hR
        rw [hy]
        rcases hR with hS | hD
        · exact absurd hS hnot
        · exact Or.inl (SimpleGraph.Reachable.refl u)
    · have hadj : (T.deleteEdges {s(u, v)}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy, by simpa using h⟩
      rcases hR with hS | hD
      · exact Or.inl (hS.trans hadj.reachable)
      · exact Or.inr (hD.trans hadj.reachable)
  have key : ∀ {a b : V} (p : T.Walk a b),
      ((T.deleteEdges {s(u, v)}).Reachable u a ∨ (T.deleteEdges {s(u, v)}).Reachable v a) →
      ((T.deleteEdges {s(u, v)}).Reachable u b ∨ (T.deleteEdges {s(u, v)}).Reachable v b) := by
    intro a b p
    induction p with
    | nil => intro h; exact h
    | cons hxy p' ih => intro h; exact ih (hstep hxy h)
  intro x
  obtain ⟨p, _⟩ := (hT.connected.preconnected u x).exists_isPath
  exact key p (Or.inl (SimpleGraph.Reachable.refl u))

/-! ## 权重账本、树的自身最小性与跨割边 -/

/-- 边权和也可以写成在有限边集 `edgeFinset` 上的和。 -/
theorem wsum_eq_sum_edgeFinset (w : Sym2 V → ℕ) (T : SimpleGraph V) :
    wsum w T = ∑ e ∈ T.edgeFinset, w e := by
  classical
  rw [wsum]
  have hset : Finset.univ.filter (fun e : Sym2 V => e ∈ T.edgeSet) = T.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [← Finset.sum_filter, hset]

/-- 删掉一条边后，权重账本只少掉这一条边的权重。 -/
theorem wsum_deleteEdges_singleton (w : Sym2 V → ℕ) (H : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ H.edgeSet) :
    wsum w H = wsum w (H.deleteEdges {e}) + w e := by
  classical
  have hmemDel : e ∉ (H.deleteEdges {e}).edgeSet := by simp
  have hterm : ∀ x : Sym2 V, x ≠ e →
      (if x ∈ H.edgeSet then w x else 0)
        = (if x ∈ (H.deleteEdges {e}).edgeSet then w x else 0) := by
    intro x hxe
    by_cases hxH : x ∈ H.edgeSet
    · have hxDel : x ∈ (H.deleteEdges {e}).edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨hxH, by simpa using hxe⟩
      simp [hxH, hxDel, hxe]
    · have hxDel : x ∉ (H.deleteEdges {e}).edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact fun h => hxH h.1
      simp [hxH, hxDel, hxe]
  have hH : wsum w H =
      w e + ∑ x ∈ ({e}ᶜ : Finset (Sym2 V)), (if x ∈ H.edgeSet then w x else 0) := by
    rw [wsum, Fintype.sum_eq_add_sum_compl e]
    simp [he]
  have hD : wsum w (H.deleteEdges {e}) =
      ∑ x ∈ ({e}ᶜ : Finset (Sym2 V)),
        (if x ∈ (H.deleteEdges {e}).edgeSet then w x else 0) := by
    rw [wsum, Fintype.sum_eq_add_sum_compl e]
    simp [hmemDel]
  rw [hH, hD, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  exact hterm x (by simpa using hx)

/-- 往图里加一条原来没有的边，权重账本只多出这条边的权重。 -/
theorem wsum_sup_edge (w : Sym2 V → ℕ) (H : SimpleGraph V) {x y : V}
    (hxy : x ≠ y) (hnot : ¬ H.Adj x y) :
    wsum w (H ⊔ SimpleGraph.edge x y) = wsum w H + w s(x, y) := by
  classical
  have hfnotH : s(x, y) ∉ H.edgeSet := by simpa using hnot
  have hterm : ∀ z : Sym2 V, z ≠ s(x, y) →
      (if z ∈ (H ⊔ SimpleGraph.edge x y).edgeSet then w z else 0)
        = (if z ∈ H.edgeSet then w z else 0) := by
    intro z hzf
    by_cases hzH : z ∈ H.edgeSet
    · have hzSup : z ∈ (H ⊔ SimpleGraph.edge x y).edgeSet := by
        rw [SimpleGraph.edgeSet_sup]
        exact Or.inl hzH
      simp [hzSup, hzH, hzf]
    · have hzSup : z ∉ (H ⊔ SimpleGraph.edge x y).edgeSet := by
        rw [SimpleGraph.edgeSet_sup]
        rintro (h | h)
        · exact hzH h
        · have hzEdge : z ∈ (SimpleGraph.edge x y).edgeSet := h
          rw [SimpleGraph.edgeSet_edge_of_ne hxy] at hzEdge
          exact hzf (by simpa using hzEdge)
      simp [hzSup, hzH, hzf]
  have hfSup : s(x, y) ∈ (H ⊔ SimpleGraph.edge x y).edgeSet := by
    rw [SimpleGraph.edgeSet_sup]
    exact Or.inr (by rw [SimpleGraph.edgeSet_edge_of_ne hxy]; simp)
  have hL : wsum w (H ⊔ SimpleGraph.edge x y) =
      w s(x, y) + ∑ z ∈ ({s(x, y)}ᶜ : Finset (Sym2 V)),
        (if z ∈ (H ⊔ SimpleGraph.edge x y).edgeSet then w z else 0) := by
    rw [wsum, Fintype.sum_eq_add_sum_compl s(x, y)]
    simp [hfSup, hnot, hxy]
  have hR : wsum w H =
      ∑ z ∈ ({s(x, y)}ᶜ : Finset (Sym2 V)), (if z ∈ H.edgeSet then w z else 0) := by
    rw [wsum, Fintype.sum_eq_add_sum_compl s(x, y)]
    simp [hfnotH]
  rw [hL, hR, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  exact hterm z (by simpa using hz)

/-- 删掉一条边后，边数恰好减一。 -/
theorem ncard_deleteEdges_singleton_add_one (H : SimpleGraph V) {e : Sym2 V}
    (he : e ∈ H.edgeSet) :
    (H.deleteEdges {e}).edgeSet.ncard + 1 = H.edgeSet.ncard := by
  have hins : insert e (H.edgeSet \ {e}) = H.edgeSet := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hx, _⟩)
      · exact he
      · exact hx
    · intro hx
      by_cases h : x = e
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
  have hna : e ∉ H.edgeSet \ {e} := by simp
  have hcard := Set.ncard_insert_of_notMem hna (Set.toFinite _)
  rw [hins] at hcard
  rw [SimpleGraph.edgeSet_deleteEdges]
  exact hcard.symm

/-- 树本身就是它自己的最小生成树。 -/
theorem isMST_self (w : Sym2 V → ℕ) {H : SimpleGraph V} (hH : H.IsTree) :
    IsMST H w H := by
  classical
  refine ⟨⟨le_rfl, hH⟩, ?_⟩
  intro T' hT'
  have hT'H : T' = H := by
    have hsub : T'.edgeSet ⊆ H.edgeSet :=
      SimpleGraph.edgeSet_subset_edgeSet.mpr hT'.1
    have hHcard := hH.ncard_edgeSet_add_one
    have hTcard := hT'.2.ncard_edgeSet_add_one
    have hle : H.edgeSet.ncard ≤ T'.edgeSet.ncard := by omega
    exact SimpleGraph.edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le hsub hle)
  rw [hT'H]

/-- 沿一条从 `A` 内走到 `A` 外的走，途中必有一条边从 `A` 内跨到 `A` 外。 -/
theorem exists_crossing {H : SimpleGraph V} {A : Set V} {u v : V}
    (p : H.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x y : V, H.Adj x y ∧ x ∈ A ∧ y ∉ A ∧ s(x, y) ∈ p.edges := by
  revert hu hv
  induction p with
  | nil => intro hu hv; exact (hv hu).elim
  | @cons a b c hab rest ih =>
      intro ha hc
      by_cases hb : b ∈ A
      · obtain ⟨x, y, hxy, hxA, hyA, hmem⟩ := ih hb hc
        refine ⟨x, y, hxy, hxA, hyA, ?_⟩
        simp [hmem]
      · refine ⟨a, b, hab, ha, hb, ?_⟩
        simp

/-- 在 `H.deleteEdges {s(u,v)}` 中从 `u` 到 `v` 的路加上边 `s(u,v)` 成为 `H` 中的圈，
因此路上的边都不是桥。 -/
theorem not_isBridge_of_mem_path {H : SimpleGraph V} {u v : V} (hAdj : H.Adj u v)
    (Q : (H.deleteEdges {s(u, v)}).Walk u v) (hQ : Q.IsPath) {f : Sym2 V}
    (hfQ : f ∈ Q.edges) : ¬ H.IsBridge f := by
  classical
  let P : H.Walk u v := Q.mapLe (SimpleGraph.deleteEdges_le {s(u, v)})
  have hPpath : P.IsPath := hQ.mapLe (SimpleGraph.deleteEdges_le {s(u, v)})
  have hnotE : s(u, v) ∉ P.edges := by
    intro hmem
    have hmemQ : s(u, v) ∈ Q.edges := by
      simpa [P, SimpleGraph.Walk.edges_mapLe_eq_edges] using hmem
    have hmemEdge := Q.edges_subset_edgeSet hmemQ
    rw [SimpleGraph.edgeSet_deleteEdges] at hmemEdge
    exact hmemEdge.2 (by simp)
  let p : H.Walk v u := P.reverse
  have hp : p.IsPath := hPpath.reverse
  have hep : s(u, v) ∉ p.edges := by
    simpa [p] using hnotE
  have hcyc : (SimpleGraph.Walk.cons hAdj p).IsCycle :=
    (SimpleGraph.Walk.cons_isCycle_iff p hAdj).mpr ⟨hp, hep⟩
  have hfP : f ∈ P.edges := by
    simpa [P, SimpleGraph.Walk.edges_mapLe_eq_edges] using hfQ
  have hfp : f ∈ p.edges := by
    simpa [p] using hfP
  have hfcycle : f ∈ (SimpleGraph.Walk.cons hAdj p).edges := by
    simpa [hfp]
  intro hb
  exact (SimpleGraph.IsBridge.notMem_edges_of_isCycle hb hcyc) hfcycle

/-- 换边引理：连通图中，若 `e` 是权重最大的非桥边，则存在一棵不含 `e` 的最小生成树。 -/
theorem exists_isMST_notMem_of_isMaxNonBridge [Nonempty V] (w : Sym2 V → ℕ)
    {H : SimpleGraph V} (hconn : H.Connected) {e : Sym2 V}
    (hmax : IsMaxNonBridge w H e) :
    ∃ T, IsMST H w T ∧ e ∉ T.edgeSet := by
  classical
  obtain ⟨u, v⟩ := e
  obtain ⟨T, hT⟩ := exists_isMST hconn
  by_cases heT : s(u, v) ∈ T.edgeSet
  · have hTtree : T.IsTree := hT.1.2
    have hTleH : T ≤ H := hT.1.1
    have hAdjT : T.Adj u v := by simpa using heT
    have hAdjH : H.Adj u v := by simpa using hmax.1
    have hTbr : T.IsBridge s(u, v) :=
      (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hTtree.isAcyclic) heT
    have hnotUV : ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
      SimpleGraph.isBridge_iff.mp hTbr
    have hreachH : (H.deleteEdges {s(u, v)}).Reachable u v := by
      have hb := hmax.2.1
      rw [SimpleGraph.isBridge_iff] at hb
      exact Classical.not_not.mp hb
    obtain ⟨Q, hQpath⟩ := hreachH.exists_isPath
    let A : Set V := {z | (T.deleteEdges {s(u, v)}).Reachable u z}
    have huA : u ∈ A := SimpleGraph.Reachable.refl u
    have hvA : v ∉ A := hnotUV
    obtain ⟨x, y, hxydel, hxA, hyA, hxyQ⟩ :=
      exists_crossing (H := H.deleteEdges {s(u, v)}) (A := A) Q huA hvA
    have hxydel' := hxydel
    rw [SimpleGraph.deleteEdges_adj] at hxydel'
    have hAdjHxy : H.Adj x y := hxydel'.1
    have hfne : s(x, y) ≠ s(u, v) := by
      intro h
      exact hxydel'.2 (by simpa using h)
    have hfT : s(x, y) ∉ T.edgeSet := by
      intro hfTmem
      have hfAdjDel : (T.deleteEdges {s(u, v)}).Adj x y := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨by simpa using hfTmem, by simpa using hfne⟩
      exact hyA (hxA.trans hfAdjDel.reachable)
    have hnotReachXY : ¬ (T.deleteEdges {s(u, v)}).Reachable x y := by
      intro h
      exact hyA (hxA.trans h)
    have hnotXY : ¬ (T.deleteEdges {s(u, v)}).Adj x y :=
      fun h => hnotReachXY h.reachable
    have hf_nb : ¬ H.IsBridge s(x, y) :=
      not_isBridge_of_mem_path hAdjH Q hQpath hxyQ
    have hf_edgeH : s(x, y) ∈ H.edgeSet := by simpa using hAdjHxy
    have hwf : w s(x, y) ≤ w s(u, v) := hmax.2.2 (s(x, y)) hf_edgeH hf_nb
    let T' : SimpleGraph V := T.deleteEdges {s(u, v)} ⊔ SimpleGraph.edge x y
    have hTe_le_T' : T.deleteEdges {s(u, v)} ≤ T' := le_sup_left
    have hEdge_le_T' : SimpleGraph.edge x y ≤ T' := le_sup_right
    have hxyEdgeAdj : (SimpleGraph.edge x y).Adj x y :=
      (SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, hAdjHxy.ne⟩
    have hxyT' : T'.Adj x y := hEdge_le_T' hxyEdgeAdj
    have hTe_le_He : T.deleteEdges {s(u, v)} ≤ H.deleteEdges {s(u, v)} :=
      SimpleGraph.deleteEdges_mono (s := {s(u, v)}) hTleH
    have hEdge_le_He : SimpleGraph.edge x y ≤ H.deleteEdges {s(u, v)} := by
      rw [SimpleGraph.edge_le_iff]
      refine Or.inr ?_
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hAdjHxy, by simpa using hfne⟩
    have hT'leDel : T' ≤ H.deleteEdges {s(u, v)} := sup_le hTe_le_He hEdge_le_He
    have hT'leH : T' ≤ H := hT'leDel.trans (SimpleGraph.deleteEdges_le _)
    have hvy : (T.deleteEdges {s(u, v)}).Reachable v y := by
      rcases two_classes hTtree hAdjT y with h | h
      · exact absurd h hyA
      · exact h
    have huv' : T'.Reachable u v := by
      have hux' : T'.Reachable u x := hxA.mono hTe_le_T'
      have hxyR : T'.Reachable x y := hxyT'.reachable
      have hyv' : T'.Reachable y v := (hvy.mono hTe_le_T').symm
      exact hux'.trans (hxyR.trans hyv')
    have huz : ∀ z : V, T'.Reachable u z := by
      intro z
      rcases two_classes hTtree hAdjT z with h | h
      · exact h.mono hTe_le_T'
      · exact huv'.trans (h.mono hTe_le_T')
    have hpreT' : T'.Preconnected := by
      intro a b
      exact (huz a).symm.trans (huz b)
    have hAcycDel : (T.deleteEdges {s(u, v)}).IsAcyclic :=
      hTtree.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(u, v)})
    have hT'acyc : T'.IsAcyclic := hAcycDel.sup_edge_of_not_reachable hnotReachXY
    have hT'tree : T'.IsTree := ⟨⟨hpreT'⟩, hT'acyc⟩
    have hwT : wsum w T = wsum w (T.deleteEdges {s(u, v)}) + w s(u, v) :=
      wsum_deleteEdges_singleton w T heT
    have hwT' : wsum w T' = wsum w (T.deleteEdges {s(u, v)}) + w s(x, y) :=
      wsum_sup_edge w (T.deleteEdges {s(u, v)}) hAdjHxy.ne hnotXY
    have hle : wsum w T' ≤ wsum w T := by
      rw [hwT', hwT]
      exact Nat.add_le_add_left hwf _
    have hT'MST : IsMST H w T' := by
      refine ⟨⟨hT'leH, hT'tree⟩, ?_⟩
      intro S hS
      exact le_trans hle (hT.2 S hS)
    have heNotT' : s(u, v) ∉ T'.edgeSet := by
      intro hmem
      have hadj : T'.Adj u v := by simpa using hmem
      have hadjDel : (H.deleteEdges {s(u, v)}).Adj u v := hT'leDel hadj
      rw [SimpleGraph.deleteEdges_adj] at hadjDel
      exact hadjDel.2 (by simp)
    exact ⟨T', hT'MST, heNotT'⟩
  · exact ⟨T, hT, heT⟩

/-- 如果删掉最大非桥边之后的图有一棵最小生成树，那么这棵树也是原图的最小生成树。 -/
theorem isMST_of_isMST_deleteEdges [Nonempty V] (w : Sym2 V → ℕ) {H : SimpleGraph V}
    (hconn : H.Connected) {e : Sym2 V} (hmax : IsMaxNonBridge w H e) {R : SimpleGraph V}
    (hR : IsMST (H.deleteEdges {e}) w R) : IsMST H w R := by
  classical
  obtain ⟨M, hM, heM⟩ := exists_isMST_notMem_of_isMaxNonBridge w hconn hmax
  have hMleDel : M ≤ H.deleteEdges {e} := by
    intro a b hab
    have hne : s(a, b) ≠ e := by
      intro h
      exact heM (h ▸ (SimpleGraph.mem_edgeSet M).mpr hab)
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hM.1.1 hab, by simpa using hne⟩
  have hMdel : IsMST (H.deleteEdges {e}) w M := by
    refine ⟨⟨hMleDel, hM.1.2⟩, ?_⟩
    intro S hS
    exact hM.2 S ⟨hS.1.trans (SimpleGraph.deleteEdges_le {e}), hS.2⟩
  have hRleH : R ≤ H :=
    hR.1.1.trans (SimpleGraph.deleteEdges_le {e})
  refine ⟨⟨hRleH, hR.1.2⟩, ?_⟩
  intro S hS
  exact le_trans (hR.2 M hMdel.1) (hM.2 S hS)

/-- 燃料足够时，破圈法的输出就是当前图的最小生成树。 -/
theorem breakCyclesFuel_isMST [Nonempty V] (w : Sym2 V → ℕ) :
    ∀ (k : ℕ) (H : SimpleGraph V), H.Connected → H.edgeSet.ncard ≤ k →
      IsMST H w (breakCyclesFuel w k H)
  | 0, H, hconn, hk => by
      have hzero : H.edgeSet.ncard = 0 := Nat.le_zero.mp hk
      have hempty : H.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hzero
      have hbot : H = ⊥ := (SimpleGraph.edgeSet_eq_empty).mp hempty
      have htree : H.IsTree := by
        refine ⟨hconn, ?_⟩
        rw [hbot]
        exact SimpleGraph.isAcyclic_bot
      simpa [breakCyclesFuel] using isMST_self w htree
  | k + 1, H, hconn, hk => by
      by_cases hex : ∃ e, IsMaxNonBridge w H e
      · have he : IsMaxNonBridge w H (Classical.choose hex) := Classical.choose_spec hex
        have hconnDel : (H.deleteEdges {Classical.choose hex}).Connected :=
          hconn.preconnected.connected_deleteEdges_of_not_isBridge he.2.1
        have hcardDel : (H.deleteEdges {Classical.choose hex}).edgeSet.ncard ≤ k := by
          have hcard := ncard_deleteEdges_singleton_add_one H he.1
          omega
        have hIH := breakCyclesFuel_isMST w k
          (H.deleteEdges {Classical.choose hex}) hconnDel hcardDel
        have hLift := isMST_of_isMST_deleteEdges w hconn he hIH
        rw [breakCyclesFuel_step_pos hex]
        exact hLift
      · have hno : ¬ ∃ e ∈ H.edgeSet, ¬ H.IsBridge e :=
          fun h => hex ((exists_isMaxNonBridge_iff w H).mp h)
        have htree : H.IsTree := by
          refine ⟨hconn, ?_⟩
          rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
          intro e he
          by_contra hnb
          exact hno ⟨e, he, hnb⟩
        rw [breakCyclesFuel_step_neg hex]
        exact isMST_self w htree

/-- 破圈法的输出是连通图的最小生成树。 -/
theorem breakCycles_isMST [Nonempty V] {G : SimpleGraph V} (hG : G.Connected) (w : Sym2 V → ℕ) :
    IsMST G w (breakCycles w G) := by
  simpa [breakCycles] using
    breakCyclesFuel_isMST w G.edgeSet.ncard G hG (le_refl _)

end CycleBreaking
