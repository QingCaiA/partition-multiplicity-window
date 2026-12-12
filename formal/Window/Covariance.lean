import Window.Gaussian
import Window.Brownian
import Window.BrownianSteps

/-! The full mixed-moment assertion in Theorem 1.
The hypotheses are exactly a standard Brownian motion and an entire real-on-real
version of its stated L² stochastic integral. Neither a covariance formula nor
convergence in law of the partition processes is assumed. This theorem by itself
does not construct such a version or prove the partition limit.
-/
noncomputable section
open MeasureTheory
open Window.Derivatives Window.Targets
namespace Window

theorem derivative_covariance : DerivativeCovariance := by
  apply Brownian.derivativeCovariance_of_covariance
  intro S m μ hμ W G hG x y
  have hi := Gaussian.brownian_product hG.1
  have hc := Gaussian.brownian_cov hG.1
  exact Brownian.covariance_of_brownSum hG
    (fun _ hN a => BrownianSteps.integrable_sq hi a hN) x y
    (BrownianSteps.tendsto_covariance hi hc x y)

end Window
