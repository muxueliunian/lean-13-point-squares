# lean-13-point-squares
Lean 4 formalization and verification experiments for Sascha Kurz’s 13-point squares conjecture.

## 当前结论

**已在 Lean 中证明下界 7。任意实平面点集的上界 7 仍未在这里证明。** 本项目也没有给出反例。

题目见 Sascha Kurz 的 [arXiv:2112.12716v2，第 33 页，猜想 53](https://arxiv.org/pdf/2112.12716v2#page=33)。[附录 D，第 53 页，表 7 及示例图](https://arxiv.org/pdf/2112.12716v2#page=53)给出范围 7 到 8 和一个达到 7 的例子。

取平面上 13 个不同的点。把四个顶点都在点集中的**所有**正方形算进去，方向和边长不限。任意两个不同正方形至多共用一个顶点。猜想说这样的点集最多有 7 个正方形。

`Kurz.Conjecture53` 是上界命题的定义。这里 `Point` 为 `ℝ × ℝ`，`Finset` 表示无重复元素的有限集。

```lean
def Bound (n k : ℕ) : Prop :=
  ∀ P : Finset Point, P.card = n → Compatible (squares P) → (squares P).card ≤ k

def Conjecture53 : Prop := Bound 13 7
```

## 复现

需要 Git 和 [elan](https://github.com/leanprover/elan)。在仓库根目录执行以下命令。首次运行需要联网获取工具链和依赖。项目固定 Lean 4.24.0 和 [mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)，并附有 Lake 生成的依赖锁文件。

```sh
lake env lean --version
lake exe cache get Mathlib.Data.Real.Basic Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Card Mathlib.Data.Finset.Prod Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum
lake build
lake env lean Squares.lean
lake env lean Kurz13.lean
```

`lake build` 编译四个模块。最后两条命令单独重放实例和主定理的检查。部分输出如下。

```text
(13, 7, true)
'Kurz.verified_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kurz.extract_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
Kurz.upperSeven_of_extraction_and_classification (hex : Extraction8) (hcl : Classification) : Conjecture53
```

## 验证范围

| 文件 | 已由 Lean 检查的内容 |
| --- | --- |
| [Squares.lean](Squares.lean) | `mem_squares_real` 证明枚举与实平面的度量定义等价。`squares_lift` 把整数计算严格转为实数点集上的结论。`verified_example` 同时证明点数为 13、正方形数为 7、所有不同正方形至多共用一个顶点。 |
| [Average.lean](Average.lean) | 删点计数、顶点参与次数及共点对计数。若选定 8 个满足限制的正方形，28 对中至少 25 对共用顶点。 |
| [Extensions.lean](Extensions.lean) | 对四组给定的 11 点集证明 `certA` 至 `certD`。`new_corner_integral` 证明若一个新实数点和三个已有整数点组成正方形，它一定在枚举的整数候选点中。 |
| [Kurz13.lean](Kurz13.lean) | `lowerSeven` 给出下界。`upperSeven_of_seed` 证明包含任一已核验 11 点集的合规 13 点集至多有 7 个正方形。新增两点允许任意实坐标。另有删点归约、子族提取和下述条件定理。 |

### 实例与去重

下图从附录 D 最右侧示例转录，左下角是坐标原点，横轴向右，纵轴向上。`x` 代表选取的点。

```text
.xxxx..
.....x.
..x...x
.x..x..
x...x..
....x..
....x..
```

程序遍历每一条非零有向边，逆时针转 90° 补全另外两点，再用 `Finset.image` 按顶点集合去重。斜边和反向边都参加枚举。`isSquare_iff_metric` 证明几何条件等价于存在一个平行四边形，两条邻边垂直、等长且长度为正，允许两种朝向。

### 两条上界路径

1. `upperEight_of_twelve` 证明 `Bound 12 6 → Bound 13 8`。每个正方形在 13 次删点中恰好保留 9 次，故在前提成立时正方形总数乘以 9 至多为 78。论文中 12 点至多 6 个正方形的计算结论**仍是参数**，本项目未独立形式化该前提。
2. `upperSeven_of_extraction_and_classification` 不依赖 12 点上界。假如存在反例，标记其中 8 个正方形。`core_of_eight` 证明可以删点并取消部分标记，得到有 $r+5$ 个点、$5\le r\le8$ 个标记的子配置，每个点至少属于两个标记。所有正方形始终受共点限制。`extract_le_seven` 解决了 $r=5,6,7$ 的提取步骤。

证明第二条路径还需要以下两个引理。两者都在定理类型中显式列出。

- **`Extraction8`** 需要从剩下的 8 个标记正方形中选出 5 个，使每一对恰共用一个顶点，且这 5 个正方形合计至多用到 11 个顶点。
- **`Classification`** 需要证明任意满足上述条件且其顶点集上全部正方形都合规的五方形配置，在保持两种补点运算的平面单射下，其顶点集的像包含四个给定 11 点集中的一个。这也要求排除只占 10 点的情形。

一旦有这两个引理，即可使用已证明的补点结论。其关键在于两个新点至多共同出现在一个正方形中。若最终有至少 8 个，就可以先补一个能形成新正方形的点，再补另一个。整个归约没有对原始实数坐标预设格点范围。

## 信任边界

`#eval` 只展示结果。具体实例和四组有限检查由 `decide +kernel` 证明。项目未使用 `sorry`、`admit`、`native_decide` 或自设公理，也不把外部程序结果作为证明。关键定理的 `#print axioms` 输出仅含 Lean 标准的 `propext`、`Classical.choice` 和 `Quot.sound`。复现依赖指定的 Lean 内核与导入的 mathlib 模块。图示转录和原论文与形式化题意之间的对应仍需读者核对。条件定理的前提属于定理参数，查看公理列表时还须同时查看定理类型。
