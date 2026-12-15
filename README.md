# 破圈法求最小生成树：Lean 4 + Mathlib 形式化

源文件：[MathlibMst.lean](MathlibMst.lean)

本目录把“破圈法（cycle-breaking）求最小生成树”完整形式化到 Lean 4 / Mathlib。
最终结论是：

```lean
theorem breakCycles_isMST [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    (w : Sym2 V → ℕ) :
    IsMST G w (breakCycles w G)
```

其中：

- `V` 是有限类型（`[Fintype V]`），并有可判定相等（`[DecidableEq V]`）；
- `w : Sym2 V → ℕ` 给每条无向边一个自然数权重；
- `G.Connected` 表示图连通；
- `breakCycles w G` 是算法输出；
- `IsMST G w T` 表示：`T` 是 `G` 的生成树，且对所有生成树 `T'`，都有
  `wsum w T ≤ wsum w T'`。

证明没有 `sorry`，也没有新增公理。最终自查结果：

```text
'CycleBreaking.breakCycles_isMST' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

也就是 Lean/Mathlib 的三个标准公理，没有 `sorryAx`。

---

## 一句话思路

> 反复删掉当前图中“权重最大的非桥边”。

- 删非桥边：**不破坏连通性**；
- 删权重最大的非桥边：**不破坏最小生成树的最小权重**（换边引理）；
- 每次少一条边，所以一定会停；
- 停下来时没有非桥边，连通图里每条边都是桥，所以图是树；
- 于是这个树就是最小生成树。

下面把每一步展开。

---

## 1. 算法定义

### 1.1 带燃料的删边过程

```lean
noncomputable def breakCyclesFuel (w : Sym2 V → ℕ) :
    ℕ → SimpleGraph V → SimpleGraph V
  | 0, H => H
  | k + 1, H =>
    if h : ∃ e, IsMaxNonBridge w H e then
      breakCyclesFuel w k (H.deleteEdges {Classical.choose h})
    else H
```

其中：

```lean
def IsMaxNonBridge (w : Sym2 V → ℕ) (H : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ H.edgeSet ∧ ¬ H.IsBridge e ∧
    ∀ f ∈ H.edgeSet, ¬ H.IsBridge f → w f ≤ w e
```

也就是：`e` 属于 `H` 的边集，不是桥，并且在所有非桥边里权重最大。

`breakCycles` 把燃料设成当前图的边数：

```lean
noncomputable def breakCycles (w : Sym2 V → ℕ) (G : SimpleGraph V) : SimpleGraph V :=
  breakCyclesFuel w G.edgeSet.ncard G
```

因为每一步恰好删一条边，燃料给到边数就绝对够用。

### 1.2 为什么必须选“权重最大的非桥边”？

如果只是任选一条非桥边删掉，算法确实能生成生成树，但不一定是**最小**生成树。

反例：一个三角形，三条边权重是 `10, 1, 1`。三条边都不是桥，如果任意选择删掉一条权重为 `1` 的边，剩下的是权重 `10 + 1 = 11` 的树；而最优生成树是两条权重为 `1` 的边，总权重是 `2`。

所以“最大非桥边”这个选择不是装饰，它是最小性证明的核心。

---

## 2. 数学证明的骨架

设 `H` 是一个连通图，边权为 `w`。记 `μ(H)` 为 `H` 的所有生成树中总权重的最小值。

### 2.1 非桥边删除保持连通

这是算法能一直进行下去的前提。Mathlib 里已有：

```lean
SimpleGraph.Reachable.reachable_deleteEdges_of_not_isBridge
```

它说明：删掉一条非桥边后，原来的任意可达关系仍然成立。因此：

```lean
preconnected_breakCyclesFuel :
  H.Preconnected → (breakCyclesFuel w k H).Preconnected
```

### 2.2 停下来时一定是树

`breakCyclesFuel_bridge` 证明了：燃料不少于当前边数时，输出图的每一条边都是桥。一个连通图如果每条边都是桥，就没有圈，因此是树。对应定理：

```lean
breakCyclesFuel_bridge
breakCycles_isTree
```

这里 `breakCycles_isTree` 的结论是：

```lean
(hG : G.Connected) → (breakCycles w G).IsTree
```

---

## 3. 核心：换边引理

这是整个形式化里最有意思的部分。

### 3.1 目标

设 `e` 是 `H` 中权重最大的非桥边。证明：

> 存在一棵 `H` 的最小生成树 `T`，使得 `e ∉ T.edgeSet`。

形式化名称：

```lean
theorem exists_isMST_notMem_of_isMaxNonBridge [Nonempty V] (w : Sym2 V → ℕ)
    {H : SimpleGraph V} (hconn : H.Connected) {e : Sym2 V}
    (hmax : IsMaxNonBridge w H e) :
    ∃ T, IsMST H w T ∧ e ∉ T.edgeSet
```

### 3.2 证明草图

先取任意一棵 `H` 的最小生成树 `T`。

#### 情况一：`e ∉ T`

那 `T` 本身就已经满足要求。

#### 情况二：`e ∈ T`

设 `e = s(u, v)`，且 `T.Adj u v`。

从树 `T` 中删掉边 `e`，树分成两个连通块。已有引理：

```lean
theorem two_classes {T : SimpleGraph V} {u v : V}
    (hT : T.IsTree) (huv : T.Adj u v) :
    ∀ x, (T.deleteEdges {s(u, v)}).Reachable u x ∨
         (T.deleteEdges {s(u, v)}).Reachable v x
```

它把全部顶点划分成两片：

- `A`：在 `T.deleteEdges {e}` 中可以从 `u` 到达；
- `B`：在 `T.deleteEdges {e}` 中可以从 `v` 到达。

因为 `e` 在 `H` 中不是桥，所以 `H.deleteEdges {e}` 中仍然存在一条从 `u` 到 `v` 的路 `Q`。

沿 `Q` 从 `A` 走到 `B`，途中一定有一条边跨过这两个点集。形式化引理是：

```lean
theorem exists_crossing {H : SimpleGraph V} {A : Set V} {u v : V}
    (p : H.Walk u v) (hu : u ∈ A) (hv : v ∉ A) :
    ∃ x y : V, H.Adj x y ∧ x ∈ A ∧ y ∉ A ∧ s(x, y) ∈ p.edges
```

这条跨割边 `f = s(x, y)` 有两个关键性质：

1. `f ∉ T.edgeSet`：因为 `T.deleteEdges {e}` 中，跨 `A`、`B` 的树边只有被删掉的 `e`；
2. `f` 在 `H` 中不是桥：因为 `f` 落在圈 `Q + e` 上。

第二条由以下引理完成：

```lean
theorem not_isBridge_of_mem_path {H : SimpleGraph V} {u v : V}
    (hAdj : H.Adj u v)
    (Q : (H.deleteEdges {s(u, v)}).Walk u v) (hQ : Q.IsPath) {f : Sym2 V}
    (hfQ : f ∈ Q.edges) : ¬ H.IsBridge f
```

由 `e` 的最大性，立刻得到：

```text
w(f) ≤ w(e)
```

现在做换边：

```text
T' = T.deleteEdges {e} ⊔ SimpleGraph.edge x y
```

即从 `T` 中删掉 `e`，再加入 `f`。

- `T'` 连通：`f` 正好连接了 `T - e` 的两个连通块；
- `T'` 无圈：`x, y` 在 `T.deleteEdges {e}` 中互不可达，加入一条连接它们的边不会成圈。Mathlib 已有：
  `SimpleGraph.IsAcyclic.sup_edge_of_not_reachable`；
- `T'` 的权重：

  ```text
  wsum w T' = wsum w (T.deleteEdges {e}) + w(f)
            = wsum w T - w(e) + w(f)
            ≤ wsum w T
  ```

因为 `T` 是最小生成树，`T'` 是生成树，所以 `wsum w T ≤ wsum w T'`。
于是权重相等，`T'` 也是最小生成树，并且不含 `e`。

这就是换边引理。

### 3.3 从“避开 e 的 MST”到“删边后 MST 的最小权重”

换边引理还有一个直接推论：

```lean
theorem isMST_of_isMST_deleteEdges [Nonempty V] (w : Sym2 V → ℕ)
    {H : SimpleGraph V} (hconn : H.Connected) {e : Sym2 V}
    (hmax : IsMaxNonBridge w H e) {R : SimpleGraph V}
    (hR : IsMST (H.deleteEdges {e}) w R) :
    IsMST H w R
```

它的证明思路是：

- 用换边引理取一棵不含 `e` 的 MST `M`；
- `M` 是 `H.deleteEdges {e}` 的生成树；
- `R` 是 `H.deleteEdges {e}` 的 MST，所以 `wsum w R ≤ wsum w M`；
- `M` 是 `H` 的 MST，所以对所有生成树 `S`，`wsum w M ≤ wsum w S`；
- 传递得到 `wsum w R ≤ wsum w S`。

换句话说：

> 如果删掉最大非桥边后的图有 MST `R`，那 `R` 也是原图的 MST。

---

## 4. 用燃料归纳收尾

算法是带燃料的递归，所以最终主证明也用燃料 `k` 做归纳：

```lean
theorem breakCyclesFuel_isMST [Nonempty V] (w : Sym2 V → ℕ) :
    ∀ (k : ℕ) (H : SimpleGraph V), H.Connected → H.edgeSet.ncard ≤ k →
      IsMST H w (breakCyclesFuel w k H)
```

### 基例 `k = 0`

如果 `H.Connected` 且 `H.edgeSet.ncard ≤ 0`，那 `H` 没有边。
一个没有边的连通图就是一棵树；而一棵树本身就是它自己的 MST：

```lean
theorem isMST_self (w : Sym2 V → ℕ) {H : SimpleGraph V} (hH : H.IsTree) :
    IsMST H w H
```

### 归纳步 `k → k + 1`

分两种情况：

1. **还有最大非桥边** `e`：
   - 删掉 `e` 后 `H.deleteEdges {e}` 仍连通；
   - 边数减少 1，所以燃料 `k` 够用；
   - 归纳假设给出 `breakCyclesFuel w k (H.deleteEdges {e})` 是删边后图的 MST；
   - 用 `isMST_of_isMST_deleteEdges` 将它提升为原图 `H` 的 MST。

2. **没有非桥边**：
   - 那 `H` 的每条边都是桥；
   - 结合连通性，`H` 是树；
   - 算法这一步直接停，输出就是 `H`；
   - 用 `isMST_self` 完成。

最后把 `k` 取成 `G.edgeSet.ncard`，就得到：

```lean
theorem breakCycles_isMST [Nonempty V] {G : SimpleGraph V} (hG : G.Connected)
    (w : Sym2 V → ℕ) :
    IsMST G w (breakCycles w G)
```

---

## 5. 文件地图

### 5.1 定义

| 名字 | 作用 |
|---|---|
| `wsum w T` | 图 `T` 的边权和 |
| `IsST G T` | `T` 是 `G` 的生成树 |
| `IsMST G w T` | `T` 是 `G` 的最小生成树 |
| `IsMaxNonBridge w H e` | `e` 是 `H` 中权重最大的非桥边 |
| `breakCyclesFuel w k H` | 带燃料的破圈法 |
| `breakCycles w G` | 燃料给足的破圈法 |

### 5.2 算法性质

| 名字 | 作用 |
|---|---|
| `exists_isMaxNonBridge` | 有非桥边就一定有最大非桥边 |
| `exists_isMaxNonBridge_iff` | 新旧判据的等价：非桥边存在 ⟺ 最大非桥边存在 |
| `breakCyclesFuel_le` | 删边过程只会得到子图 |
| `preconnected_breakCyclesFuel` | 删非桥边保持连通 |
| `breakCyclesFuel_step_pos` | 有可删边时的一步展开 |
| `breakCyclesFuel_step_neg` | 无可删边时停机 |
| `breakCyclesFuel_bridge` | 燃料够时输出每条边都是桥 |
| `breakCycles_isTree` | 连通图的输出是树 |
| `exists_isMST` | 连通图的 MST 存在 |

### 5.3 工具引理

| 名字 | 作用 |
|---|---|
| `wsum_eq_sum_edgeFinset` | 把 `wsum` 改写成 `edgeFinset` 上的和 |
| `wsum_deleteEdges_singleton` | 删一条边的权重账本 |
| `wsum_sup_edge` | 加一条新边的权重账本 |
| `ncard_deleteEdges_singleton_add_one` | 删一条边后边数恰好减一 |
| `isMST_self` | 树本身是自己的 MST |
| `exists_crossing` | 沿路从 `A` 走到 `A` 外，必有跨割边 |
| `not_isBridge_of_mem_path` | 路加一条边成圈，路上的边都不是桥 |

### 5.4 换边与最终结论

| 名字 | 作用 |
|---|---|
| `exists_isMST_notMem_of_isMaxNonBridge` | 存在不含最大非桥边的 MST |
| `isMST_of_isMST_deleteEdges` | 删边后 MST 可提升为原图 MST |
| `breakCyclesFuel_isMST` | 燃料归纳的主定理 |
| `breakCycles_isMST` | 最终结论 |

---

## 6. Lean 4 实现中的几个关键点

### 6.1 为什么用 `Sym2 V` 表示无向边

`Sym2 V` 是“无序二元组”类型，`s(u, v)` 表示无向边。这样：

- 不需要自己定义“边的规范形”；
- 不需要处理 `(u, v)` 和 `(v, u)` 的商类型；
- Mathlib 的 `SimpleGraph.edgeSet`、`IsBridge`、`Walk` 等 API 都直接适配。

`wsum` 里的：

```lean
∑ e : Sym2 V, if e ∈ T.edgeSet then w e else 0
```

是在所有可能的无向边上做和，只有真正属于 `T` 的边贡献非零权重。

### 6.2 最大非桥边：有限集上取最大

`exists_isMaxNonBridge` 使用有限集上的最大元：

```lean
Finset.exists_max_image s w hs
```

这里 `s` 是当前图中所有非桥边的有限集合（用 `Finset.univ.filter` 得到），
`w` 是权重函数。取出的元素就是 `IsMaxNonBridge w H e`。

因为 `w` 的余定义域是 `ℕ`，有线性序，所以最大元一定存在。
证明只需要有限性，不需要任何排序算法。

### 6.3 燃料而不是良基递归

算法每步删一条边，理论上可以定义成终止递归。但这里采用更工程化的写法：

```lean
breakCyclesFuel : ℕ → SimpleGraph V → SimpleGraph V
```

燃料是剩余可删次数。这样：

- 定义不需要证明终止性；
- 归纳证明的主指标是燃料 `k`；
- `breakCycles` 直接把燃料设为 `G.edgeSet.ncard`。

每删一条边，边数减少一，因此燃料永远不会提前耗尽。

### 6.4 `Walk.cons` 中的隐式中间顶点

在 `exists_crossing` 的归纳里，需要知道走中间那个顶点是否属于 `A`，
所以必须显式绑定它：

```lean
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
```

否则中间顶点只是隐式参数，后面无法判断它属于 `A` 还是 `V \ A`。

### 6.5 权重账本：避免在依赖 `if` 上直接改写

`wsum` 的定义里有：

```lean
if e ∈ T.edgeSet then w e else 0
```

如果直接对这样的条件式使用 `rw`，会遇到 `Decidable` 实例依赖条件的问题：
不同位置、不同 `Fintype` / `Decidable` 实例产生的项在语法上未必完全一致。

因此权重引理采用更稳妥的做法：用

```lean
Fintype.sum_eq_add_sum_compl
```

把一条边单独拿出来，其余项在补集上做 `Finset.sum_congr`。
这样证明不依赖在 `if` 条件内部硬改写。

### 6.6 换边后的树性质

换边后得到：

```lean
T' = T.deleteEdges {e} ⊔ SimpleGraph.edge x y
```

- **连通性**：用 `two_classes` 证明 `T.deleteEdges {e}` 只有 `A`、`B` 两片，
  而 `f = s(x, y)` 跨接两片；
- **无圈性**：因为 `x, y` 在 `T.deleteEdges {e}` 中不可达，
  调用 `SimpleGraph.IsAcyclic.sup_edge_of_not_reachable`；
- **权重**：用 `wsum_deleteEdges_singleton` 和 `wsum_sup_edge`。

---

## 7. 复现验证

在 Lean 项目目录（当前环境是 `F:\Lean_4\mst-lean`）中：

```powershell
lake env lean MathlibMst.lean
```

当前结果：

```text
exit=0
errors=0
```

文件中没有 `sorry`，没有新增 `axiom`。

如果再次自查公理依赖，可以在文件末尾临时加入：

```lean
#print axioms CycleBreaking.breakCycles_isMST
```

然后重新编译，得到：

```text
'CycleBreaking.breakCycles_isMST' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

（`#print axioms` 是验证命令，最终源文件中未保留。）

编译时仍有一些 linter 警告，主要来自未使用的 section 变量、
旧式 `dif_pos`/`dif_neg` 提示和个别未使用的 `simp` 参数；
它们不影响定理的正确性和公理依赖。

---

## 8. 建议的阅读顺序

如果想快速抓住主线，推荐按这个顺序读：

1. 先读文件开头的 `wsum`、`IsST`、`IsMST`、`IsMaxNonBridge`；
2. 读 `breakCyclesFuel` 和 `breakCycles` 的定义；
3. 读 `breakCyclesFuel_bridge` 与 `breakCycles_isTree`，理解“为什么最后是树”；
4. 读 `two_classes`、`exists_crossing`、`not_isBridge_of_mem_path`；
5. 重点读 `exists_isMST_notMem_of_isMaxNonBridge`，这是数学上最核心的换边论证；
6. 读 `isMST_of_isMST_deleteEdges` 和 `breakCyclesFuel_isMST`；
7. 最后看 `breakCycles_isMST`。

整份证明的核心其实只有一句话：

> **最大非桥边可以在不增大任何生成树权重的前提下被删掉。**

剩下的工作，都是把这句话翻译成 Lean 4 能接受的逐步推理。
