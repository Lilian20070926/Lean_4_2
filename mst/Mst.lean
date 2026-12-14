/-
破圈法（cycle-breaking）求最小生成树 —— 纯 Lean 4 核心库版本（不依赖 Mathlib）。

第一阶段（本文件）：图论基础设施 + "删圈边不破坏连通性"。
第二阶段（下一步）：算法 + 输出无圈 + 换边引理 + 最小性。

编码选择：
* 顶点 = `Fin n`：核心库没有 Fintype，这样"有限"是白给的。
* 边 = `Fin n × Fin n` 的规范形 `mk u v`，避免商类型。
* 走 = 顶点列表 + 归纳定义；可达 = 自反封闭 + 存在一条走。
  所有证明都是 `List` 归纳，不碰商类型或传递闭包。
* 森林 = 桥式定义（没有边能被绕过去）。它和算法判据字面同构，
  省掉"圈"这一整套 API。
-/

set_option linter.deprecated false
set_option linter.unusedVariables false

namespace CycleBreaking

variable {n : Nat}

/-! ## 1. 边、规范形、删除、包含 -/

abbrev Edge (n : Nat) := Fin n × Fin n

/-- 无向边的规范表示。 -/
def mk (u v : Fin n) : Edge n := if u < v then (u, v) else (v, u)

theorem mk_comm (u v : Fin n) : mk u v = mk v u := by
  unfold mk
  by_cases h : u < v
  · have h2 : ¬ v < u := by omega
    rw [if_pos h, if_neg h2]
  · by_cases h2 : v < u
    · rw [if_neg h, if_pos h2]
    · have huv : u = v := by apply Fin.ext; omega
      subst huv
      rfl

/-- `mk a b = e` 说明 `(a,b)` 就是 `e` 或它的反向。 -/
theorem mk_eq_cases {a b : Fin n} {e : Edge n} (h : mk a b = e) :
    (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
  unfold mk at h
  split at h
  · rw [← h]; exact Or.inl ⟨rfl, rfl⟩
  · rw [← h]; exact Or.inr ⟨rfl, rfl⟩

/-- 自己写的"删第一次出现"，避开核心库按 BEq 定义的 `List.erase`。 -/
def eraseE {α : Type} [DecidableEq α] (a : α) (l : List α) : List α :=
  match l with
  | [] => []
  | b :: rest => if b = a then rest else b :: eraseE a rest

theorem mem_eraseE_of_mem {α : Type} [DecidableEq α] {a b : α} :
    ∀ {l : List α}, b ∈ eraseE a l → b ∈ l
  | [], h => by simp [eraseE] at h
  | c :: rest, h => by
    change b ∈ (if c = a then rest else c :: eraseE a rest) at h
    by_cases hc : c = a
    · rw [if_pos hc] at h
      exact List.mem_cons_of_mem c h
    · rw [if_neg hc] at h
      rw [List.mem_cons] at h ⊢
      rcases h with hbc | h'
      · exact Or.inl hbc
      · exact Or.inr (mem_eraseE_of_mem h')

theorem mem_eraseE_of_ne {α : Type} [DecidableEq α] {a b : α} :
    ∀ {l : List α}, b ∈ l → b ≠ a → b ∈ eraseE a l
  | [], h, _ => by simp at h
  | c :: rest, h, hne => by
    change b ∈ (if c = a then rest else c :: eraseE a rest)
    rw [List.mem_cons] at h
    by_cases hc : c = a
    · rw [if_pos hc]
      rcases h with hbc | h'
      · exact absurd (hbc.trans hc) hne
      · exact h'
    · rw [if_neg hc]
      rw [List.mem_cons]
      rcases h with hbc | h'
      · exact Or.inl hbc
      · exact Or.inr (mem_eraseE_of_ne h' hne)

theorem eraseE_length_le {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, (eraseE a l).length ≤ l.length
  | [] => by simp [eraseE]
  | c :: rest => by
    change (if c = a then rest else c :: eraseE a rest).length ≤ (c :: rest).length
    by_cases hc : c = a
    · rw [if_pos hc]; simp
    · rw [if_neg hc]; simp
      have := eraseE_length_le a rest
      omega

theorem eraseE_length_lt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → (eraseE a l).length < l.length
  | [], h => by simp at h
  | c :: rest, h => by
    change (if c = a then rest else c :: eraseE a rest).length < (c :: rest).length
    by_cases hc : c = a
    · rw [if_pos hc]; simp
    · rw [if_neg hc]; simp
      have hmem : a ∈ rest := by
        rw [List.mem_cons] at h
        rcases h with hac | h'
        · exact absurd hac.symm hc
        · exact h'
      have := eraseE_length_lt hmem
      omega

/-- 边表包含。 -/
def Subset (E E' : List (Edge n)) : Prop := ∀ e, e ∈ E → e ∈ E'

theorem subset_refl (E : List (Edge n)) : Subset E E := fun _ h => h

theorem subset_trans {E₁ E₂ E₃ : List (Edge n)} (h₁ : Subset E₁ E₂) (h₂ : Subset E₂ E₃) :
    Subset E₁ E₃ := fun e he => h₂ e (h₁ e he)

theorem subset_erase {E E' : List (Edge n)} (h : Subset E E') (e : Edge n) :
    Subset (eraseE e E) E' := fun a ha => h a (mem_eraseE_of_mem ha)

/-! ## 2. 邻接、走、可达 -/

def Adj (E : List (Edge n)) (u v : Fin n) : Prop := u ≠ v ∧ mk u v ∈ E

theorem Adj.symm {E : List (Edge n)} {u v : Fin n} (h : Adj E u v) : Adj E v u :=
  ⟨Ne.symm h.1, by rw [mk_comm]; exact h.2⟩

/-- `IsWalk E u p`：从 `u` 出发，依次走过 `p` 里的顶点。 -/
def IsWalk (E : List (Edge n)) (u : Fin n) : List (Fin n) → Prop
  | [] => True
  | x :: rest => Adj E u x ∧ IsWalk E x rest

/-- 可达：`u = v`，或者存在一条走到 `v` 的走（`v` 是最后一个顶点，不进列表）。 -/
def Reach (E : List (Edge n)) (u v : Fin n) : Prop :=
  u = v ∨ ∃ p, IsWalk E u (p ++ [v])

namespace Walk

variable {E E' : List (Edge n)}

theorem nil (u : Fin n) : IsWalk E u [] := trivial

theorem cons {u x : Fin n} {rest : List (Fin n)} (h : Adj E u x) (t : IsWalk E x rest) :
    IsWalk E u (x :: rest) := ⟨h, t⟩

theorem mono (hsub : ∀ e, e ∈ E → e ∈ E') :
    ∀ {u : Fin n} {p : List (Fin n)}, IsWalk E u p → IsWalk E' u p
  | u, [], _ => trivial
  | u, x :: rest, ⟨h1, h2⟩ => ⟨⟨h1.1, hsub _ h1.2⟩, mono hsub h2⟩

/-- 把一条走到 `v` 的走在尾巴上接上从 `v` 出发的走。 -/
theorem append : ∀ {u v : Fin n} {p q : List (Fin n)},
    IsWalk E u (p ++ [v]) → IsWalk E v q → IsWalk E u (p ++ [v] ++ q)
  | u, v, [], q, h1, h2 => by
    simp [IsWalk] at h1
    exact ⟨h1, h2⟩
  | u, v, x :: rest, q, h, h2 => by
    simp at h
    exact ⟨h.1, append h.2 h2⟩

/-- 反转一条走。 -/
theorem reverse : ∀ {u v : Fin n} {p : List (Fin n)},
    IsWalk E u (p ++ [v]) → IsWalk E v (p.reverse ++ [u])
  | u, v, [], h => by
    simp [IsWalk] at h ⊢
    exact h.symm
  | u, v, x :: rest, h => by
    simp [IsWalk] at h
    have ih := reverse h.2
    have hx : IsWalk E x [u] := by
      show Adj E x u ∧ True
      exact ⟨h.1.symm, trivial⟩
    simpa only [List.reverse_cons, List.append_assoc] using append ih hx
end Walk

namespace Reach

variable {E E' : List (Edge n)} {u v w : Fin n}

theorem refl (u : Fin n) : Reach E u u := Or.inl rfl

theorem of_adj (h : Adj E u v) : Reach E u v := Or.inr ⟨[], ⟨h, trivial⟩⟩

theorem trans (h₁ : Reach E u v) (h₂ : Reach E v w) : Reach E u w := by
  rcases h₁ with rfl | ⟨p, hp⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨q, hq⟩
    · exact Or.inr ⟨p, hp⟩
    · refine Or.inr ⟨p ++ [v] ++ q, ?_⟩
      have h1 := Walk.append hp hq
      simp only [List.append_assoc] at h1 ⊢
      exact h1

theorem symm (h : Reach E u v) : Reach E v u := by
  rcases h with rfl | ⟨p, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p.reverse, Walk.reverse hp⟩

theorem mono (hsub : ∀ e, e ∈ E → e ∈ E') (h : Reach E u v) : Reach E' u v := by
  rcases h with rfl | ⟨p, hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p, Walk.mono hsub hp⟩

end Reach

/-! ## 3. 连通、圈边、森林 -/

def Connected (E : List (Edge n)) : Prop := ∀ u v : Fin n, Reach E u v

/-- 这条边现在落在某个圈上：删掉它，两端仍然互通。 -/
def Cyclic (E : List (Edge n)) (e : Edge n) : Prop :=
  e ∈ E ∧ Reach (eraseE e E) e.1 e.2

/-- 森林：没有任何一条边落在圈上。 -/
def IsForest (E : List (Edge n)) : Prop := ∀ e ∈ E, ¬ Reach (eraseE e E) e.1 e.2

theorem isForest_iff (E : List (Edge n)) : IsForest E ↔ ∀ e, ¬ Cyclic E e := by
  constructor
  · intro h e he
    exact h e he.1 he.2
  · intro h e he hr
    exact h e ⟨he, hr⟩

/-- **核心引理**：删掉一条圈边，任何可达性都不受影响。 -/
theorem reach_erase_of_cyclic {E : List (Edge n)} {e : Edge n} (hcyc : Cyclic E e) :
    ∀ {u v : Fin n}, Reach E u v → Reach (eraseE e E) u v := by
  intro u v h
  have step : ∀ {a b : Fin n}, Adj E a b → Reach (eraseE e E) a b := by
    intro a b hab
    by_cases hsame : mk a b = e
    · rcases mk_eq_cases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcyc.2
      · exact Reach.symm hcyc.2
    · exact Reach.of_adj ⟨hab.1, mem_eraseE_of_ne hab.2 hsame⟩
  rcases h with rfl | ⟨p, hp⟩
  · exact Reach.refl u
  · induction p generalizing u with
    | nil => exact step (by simpa [IsWalk] using hp)
    | cons x rest ih =>
      simp at hp
      exact Reach.trans (step hp.1) (ih hp.2)

theorem connected_erase_of_cyclic {E : List (Edge n)} {e : Edge n} (hcyc : Cyclic E e)
    (hconn : Connected E) : Connected (eraseE e E) :=
  fun u v => reach_erase_of_cyclic hcyc (hconn u v)

end CycleBreaking
