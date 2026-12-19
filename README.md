# Error scaling and phase-screen placement in photonic neural networks under spatially correlated drift

A phase screen sets one phase per waveguide, so its position in a photonic neural layer determines which paths share a correction. We study $N$-mode rectangular meshes under spatially correlated drift common to both arms of each interferometer. For even $N\ge64$ and correlation length proportional to $N$, the quadratic coefficient of the uncorrected mean squared Frobenius error after global phase alignment grows as $N^3$ for exponential and Gaussian correlations and as $N^3/\log N$ for a normalized screened heat kernel. We prove these laws for every fixed program, including those compiled from trained weights. Under direct Haar sampling, the mean quadratic cost per mode equals the variance of the corrected phase along a random path. Conditioning on the rail at each screen gives a dynamic program for optimal placement. For sparse budgets $k\ll N$, the minimum total cost has a boundary term of order $N[1+\log(N/k)]$ and an interior term of order $N^3(1+\log k)/k^\nu$, with $\nu=3$ for exponential and $\nu=4$ for Gaussian correlations. The unique minimum layout that cancels arbitrary common phases on every path uses $N/2$ screens. Path sampling covers up to 8192 modes and full complex propagation up to 256. In thermal simulations of four ResNet-18 convolutions with 2% heater-gain drift and a tracked phase reference, moving two screens from the ports to the interior raises CIFAR-10 accuracy from 44.42% to 93.25%. With the thermal filter fixed, reducing the normalized correlation length from 0.30 to 0.08 leaves an estimated gain of 0.99 percentage points.

**Hao Tan** (corresponding author) · The Hong Kong University of Science and Technology (Guangzhou)<br>
**Yinsheng Liao** · Nanyang Technological University, Singapore<br>
**Wenwen Jiang** · Guangdong University of Technology, China

[Manuscript (PDF)](paper.pdf) · [Simulation data and reproduction scripts (v1.0.0)](https://github.com/KawhiQaQ/photonic-mesh-drift/releases/tag/v1.0.0)

## Reproduce the two-screen comparison

In Fig. 3(a), how much of the optimal reduction in error can we recover with evenly spaced interior screens? Run the 32-mode Gaussian case from the repository root with Python 3.11.

```bash
python3.11 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python -m src.screen_optimum
```

| Layout | Cuts from the output | Total quadratic cost |
| --- | --- | ---: |
| Ports | 0, 32 | 471.801336 |
| Midpoints | 8, 24 | 61.503762 |
| Optimum | 9, 24 | 60.982632 |

The solver checks each cost against a direct projection onto the two screens. To vary the case, try `python -m src.screen_optimum --width 16 --kernel exp --u 0.30`. The kernels are `exp`, `gauss` and `thermal_k0`. The dense solver is intended for small even widths. For an independent interval check of the one-column shift, install `python-flint` and run `python -m src.screen_certificate`.

## Lean proofs

The [Lean project](formal/PhotonicMesh.lean) pins Lean and Mathlib. With [elan](https://github.com/leanprover/elan) on your path, run the following from the repository root.

```bash
(
  cd formal
  lake exe cache get
  lake build PhotonicMesh
  python3 audit_report.py
)
```

The audit checks the dependencies of 480 public statements across 76 modules. Each statement includes its hypotheses. The optical simulations and network accuracies are numerical results.

| Paper | Entry points |
| --- | --- |
| Fixed programs and path transport | [Brickwork](formal/PhotonicMesh/Brickwork.lean), [OpticalPaths](formal/PhotonicMesh/OpticalPaths.lean), [HaarTransport](formal/PhotonicMesh/HaarTransport.lean) |
| Optimal placement | [ScreenInnovation](formal/PhotonicMesh/ScreenInnovation.lean), [Bellman](formal/PhotonicMesh/Bellman.lean) |
| Sparse budgets and exact coverage | [Optimum](formal/PhotonicMesh/Optimum.lean), [UniformBudget](formal/PhotonicMesh/UniformBudget.lean), [ExactScreens](formal/PhotonicMesh/ExactScreens.lean) |

## Numerical experiments

Run each workflow in the order shown. The scripts write outputs and checkpoints to `results/` and cache downloaded data separately. The optical simulations compile the C++17 kernels with `c++` on first use. For parallel runs, set one BLAS thread per worker.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
```

<details>
<summary>Placement, width scaling and finite optical propagation</summary>

```bash
python -m src.screen_optimum --sweep
python -m src.width_placement
python -m src.budget_check
python -m src.midpoint_audit
python -m src.placement_control
```

The sweep supplies the small-width reference values. The separate gap calculation reaches 512 modes and the single-screen path sampler reaches 8192. The dense solver in `src.width_placement` uses several GB at 96 modes. For the finite-amplitude sweeps up to 256 modes, run

```bash
python -m src.scaled_experiments --workers 4
python -m src.wave_diagnostics --workers 4
python -m src.paired_ports --workers 4
python -m src.wave_refinement --workers 4
```

</details>

**Neural experiments.** The reference environment used Python 3.11, NumPy 2.4.6 with Apple Accelerate, SciPy 1.17.1, PyTorch 2.5.1, pandas 3.1.2 and scikit-learn 1.9.1. Run `python -c "import numpy as np; np.show_config()"` to identify the linear algebra backend. Keep each checkpoint with the PCA basis used during training. Different libraries can reverse a principal component or choose different singular vectors for the same weights. The latter can change the programmed heater powers even when the ideal transfer agrees.

<details>
<summary>Silicon heat transport and ResNet-18 on CIFAR-10</summary>

The [thermal solver](src/soi_heat.py) models the silicon layer, oxide and substrate. Run `python -m src.soi_operator 64` for the paired comparisons with and without trenches. The neural experiments additionally require PyTorch, pandas and scikit-learn.

```bash
python -m pip install torch pandas scikit-learn
export PHOTONIC_DATA="$HOME/.cache/photonic-mesh-drift"
device=cpu
python -m src.cifar_resnet --fit --device "$device"
python -m src.cifar_optics
python -m src.cifar_evaluate --device "$device"
python -m src.cifar_wide
python -m src.cifar_wide --evaluate --device "$device"
python -m src.cifar_summary
```

The [loader](src/cifar_resnet.py) downloads [CIFAR-10](https://www.cs.toronto.edu/~kriz/cifar.html) and the [pretrained ResNet-18 checkpoint](https://huggingface.co/edadaltocg/resnet18_cifar10/tree/ccacbae365101b9bfa45e1f17f4acac30c2601b2) with `curl` and verifies both hashes. Allow several GB for the optical cache. The reported CIFAR-10 runs used `device=mps` on Apple silicon.

The main accuracy comparison is in `results/cifar_resnet/summary.csv`. Select `training=noise`, `level=0.02`, `u=0.30` and compare `port` with `interior`. Run `python -m src.cifar_scaling` and `python -m src.cifar_tangent` for the trained operator tests. For the short-range control, run `python -m src.cifar_mismatch --device "$device"`.

</details>

<details>
<summary>Magnitude and attention readouts</summary>

Install PyTorch, pandas and scikit-learn as above. Place the original [Optdigits](https://doi.org/10.24432/C50P49) files `optdigits.tra` and `optdigits.tes` in `data/`. The other loaders fetch [Fashion-MNIST](https://github.com/zalandoresearch/fashion-mnist) and [UCI HAR](https://doi.org/10.24432/C54S4K).

```bash
python -m src.thermo_training
python -m src.blind_transfer digits
python -m src.transfer_tasks fashion
python -m src.blind_transfer fashion
python -m src.transfer_tasks har
python -m src.blind_transfer har
python -m src.attention_reference
python -m src.har_paired
```

</details>

## License

The [MIT License](LICENSE) covers the source code and Lean proofs. The manuscript is © 2026 Hao Tan. Third-party datasets and model weights retain their own terms.
