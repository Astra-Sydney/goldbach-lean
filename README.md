# goldbach-lean

[![Lean 4 Formal Verification CI](https://github.com/Astra-Sydney/goldbach-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/Astra-Sydney/goldbach-lean/actions/workflows/ci.yml)

基于 **Lean 4 (`v4.20.0`)** 构建的**零外部依赖、零 `sorry`、零 `native_decide`** 哥德巴赫猜想形式化验证项目，并通过 **GitHub Actions** 在每次提交与 PR 上自动执行 Lean 4 内核定理检查与公理审计。

## 核心特点

- **100% 纯内核信任链**：不依赖外部 Mathlib，不使用 `sorry` / `admit` / `native_decide`（无 `Lean.ofReduceBool` 信任逃逸），所有定理仅依赖 Lean 4 标准基础公理，并由 CI 自动运行 `#print axioms` 严格审计。
- **素性判定完全形式化**：从教科书素数定义 `IsPrime` 出发，完整证明了平方根因子判别准则及奇数试除法 `isPrimeCheck` 的**可靠性与完备性**（`isPrimeCheck_iff`），并提供可判定实例 `Decidable (IsPrime n)`。
- **结构性数学定理**：形式化证明了：
  - 强哥德巴赫猜想 $\Rightarrow$ 弱（三素数）哥德巴赫猜想（`strong_implies_weak`）及其有界版本（`strongUpTo_implies_weakUpTo`）
  - 偶数 $n \ge 6$ 的所有哥德巴赫素数分解均为奇素数（`goldbach_parts_odd`）及 $4 = 2 + 2$ 唯一性（`goldbach_four_unique`）
  - 对称半区间等价形式（`isGoldbach_iff_exists_le_half`）与 $2k$ 等价形式（`strongGoldbach_iff_double`）
  - 零重叠区间拼接定理（`goldbachRange_append_step2`），支持多区块证书无损组合
- **可证明正确的证书验证与最小素数搜索**：
  - `verifyWitnesses_sound`：将外部预计算的见证列表在 Lean 内核中检验并转化为 `GoldbachRange a b` 定理
  - `findGoldbachPrime_sound` 与 `findGoldbachPrime_minimal`：不仅证明找到的 $p$ 满足 $n = p + (n - p)$，还严格证明 $p$ 是**精确最小**的哥德巴赫素数 $p(n)$
- **已由内核认证的初始里程碑**：
  - `goldbach_up_to_2000 : GoldbachUpTo 2000`（20 个分段证书无缝拼接）
  - `weak_goldbach_up_to_2003 : WeakGoldbachUpTo 2003`（自动推论）
  - `goldbach_search_up_to_200 : GoldbachUpTo 200`（无外部见证表的自主内核验证）
  - 认证最小素数记录 $p(98)=19, p(220)=23, p(308)=31, p(556)=47, p(992)=73$ 的精确最小性定理

## 仓库结构

| 路径 | 作用 |
| --- | --- |
| `lean-toolchain` | 锁定官方 Lean 4 版本 `leanprover/lean4:v4.20.0` |
| `lakefile.toml` | Lake 构建配置（库目标 `Goldbach` + 可执行目标 `goldbach_check`） |
| `Goldbach/Basic.lean` | 素数、奇偶性、强/弱哥德巴赫猜想及区间验证核心定义 |
| `Goldbach/Primality.lean` | 平方根素性判别定理与 `isPrimeCheck` 可靠性/完备性证明 |
| `Goldbach/Theorems.lean` | 强推弱定理、奇偶性质、等价表述及区间拼接定理 |
| `Goldbach/Certificate.lean` | 见证表校验器与最小素数搜索引擎的可靠性/最小性证明 |
| `Goldbach/WitnessData.lean` | 自动生成的 `[4, 2002]` 分段最小素数见证表（非信任提示数据） |
| `Goldbach/Verified.lean` | 内核认证的有界定理、拼接定理与最小素数记录证明 |
| `Main.lean` | 编译为原生可执行程序的已验证 CLI 工具（`lake exe goldbach_check`） |
| `scripts/AuditAxioms.lean` | 公理审计脚本，在 CI 中拒绝 `sorryAx` 与 `Lean.ofReduceBool` |
| `tools/generate_witnesses.py` | 生成与独立交叉复核新区间见证模块的 Python 工具 |
| `.github/workflows/ci.yml` | GitHub Actions 自动编译、内核验证、公理审计与 CLI 冒烟测试 |

## 推送到 GitHub 并触发云端验证

1. 在 GitHub 上新建一个空仓库（例如 `goldbach-lean`，不要勾选初始化 README）。
2. 在本目录执行：

```bash
git remote add origin https://github.com/<你的用户名>/goldbach-lean.git
git branch -M main
git push -u origin main
```

3. 打开仓库的 **Actions** 页面，即可看到 `Lean 4 Formal Verification CI` 自动完成：
   - 安装 `leanprover/lean4:v4.20.0` 并执行 `lake build`（全量内核类型检查）
   - 运行 `scripts/AuditAxioms.lean` 并在 Summary 中输出所有核心定理的公理清单
   - 运行静态检查确认无 `sorry` / `admit` / `native_decide`
   - 执行 `lake exe goldbach_check 4 50000` 冒烟测试

## 扩展认证区间（PR 协作流程）

可以使用内置脚本生成新的分段认证模块，然后提交 Pull Request 由 GitHub Actions 内核自动审核：

```bash
python tools/generate_witnesses.py \
  --mode extension \
  --start 2004 \
  --end 3002 \
  --chunk-size 50 \
  --module-name Chunk_2004_3002 \
  --out Goldbach/Chunks/Chunk_2004_3002.lean
```

在 `Goldbach/Verified.lean`（或新模块）中引入并用 `goldbachRange_append_step2` 拼接后提交 PR，CI 通过即代表新区间获得 Lean 4 内核形式化认证。

## 合规说明

本项目的 GitHub Actions 工作流仅用于合法的 Lean 4 形式化定理编译、内核验证、公理审计与轻量 CI 冒烟测试，不将托管 Runner 用于脱离软件构建的长时间暴力算力消耗。
