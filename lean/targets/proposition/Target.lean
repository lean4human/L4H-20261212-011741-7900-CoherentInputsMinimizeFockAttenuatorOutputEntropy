import Mathlib

open scoped BigOperators InnerProductSpace ENNReal NNReal ComplexOrder

noncomputable abbrev FockAttenuator.FockSpace := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev FockAttenuator.TwoModeSpace := lp (fun _ : ℕ => FockAttenuator.FockSpace) 2
abbrev FockAttenuator.Operator :=
  FockAttenuator.FockSpace →L[ℂ] FockAttenuator.FockSpace

noncomputable def FockAttenuator.fock (n : ℕ) : FockAttenuator.FockSpace :=
  lp.single 2 n 1

/-- The outer coordinate of the two-mode space is the environment mode. -/
noncomputable def FockAttenuator.tensor
    (v w : FockAttenuator.FockSpace) : FockAttenuator.TwoModeSpace := by
  exact ⟨fun n => w n • v, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hs := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) w
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs
    exact (hs.summable.mul_right (‖v‖ ^ 2)).congr (fun n => by rw [norm_smul, mul_pow])⟩

noncomputable def FockAttenuator.fockPair (m n : ℕ) : FockAttenuator.TwoModeSpace :=
  FockAttenuator.tensor (FockAttenuator.fock m) (FockAttenuator.fock n)

/-- Occupation expansion for the beam splitter in Figure Two. -/
noncomputable def FockAttenuator.fockExpansion
    (t r : ℝ) (m n : ℕ) : FockAttenuator.TwoModeSpace :=
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    (((m.choose i : ℝ) * (n.choose j : ℝ) * t ^ (i : ℕ) * (-r) ^ (m - i) *
        r ^ (j : ℕ) * t ^ (n - j) *
        Real.sqrt ((i + j : ℕ).factorial : ℝ) *
        Real.sqrt ((m - i + (n - j) : ℕ).factorial : ℝ) /
        (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))) : ℂ) •
      FockAttenuator.fockPair (i + j) (m - i + (n - j))

/-- The action on every occupation pair characterizes the beam splitter on the full space. -/
def FockAttenuator.IsBeamSplitter (η : ℝ)
    (U : FockAttenuator.TwoModeSpace ≃ₗᵢ[ℂ] FockAttenuator.TwoModeSpace) : Prop :=
  ∀ m n : ℕ, U (FockAttenuator.fockPair m n) =
    FockAttenuator.fockExpansion (Real.sqrt η) (Real.sqrt (1 - η)) m n

def FockAttenuator.IsDensity (ρ : FockAttenuator.Operator) : Prop :=
  ρ.IsPositive ∧
    HasSum (fun n => (inner ℂ (FockAttenuator.fock n) (ρ (FockAttenuator.fock n))).re) 1

noncomputable def FockAttenuator.coherentCoeff (α : ℂ) (n : ℕ) : ℂ :=
  (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * α ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ)

noncomputable def FockAttenuator.coherent (α : ℂ) : FockAttenuator.FockSpace := by
  have hnorm (n : ℕ) :
      ‖FockAttenuator.coherentCoeff α n‖ ^ 2 =
        Real.exp (-‖α‖ ^ 2 / 2) ^ 2 * (‖α‖ ^ 2) ^ n / (n.factorial : ℝ) := by
    rw [FockAttenuator.coherentCoeff, norm_div, norm_mul, norm_pow]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n.factorial), pow_right_comm ‖α‖ n 2]
  have hseries : HasSum (fun n : ℕ => (‖α‖ ^ 2) ^ n / (n.factorial : ℝ))
      (Real.exp (‖α‖ ^ 2)) := by
    simpa only [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (‖α‖ ^ 2))
  have hs := hseries.mul_left (Real.exp (-‖α‖ ^ 2 / 2) ^ 2)
  have he : Real.exp (-‖α‖ ^ 2 / 2) ^ 2 * Real.exp (‖α‖ ^ 2) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hsum : HasSum (fun n : ℕ => ‖FockAttenuator.coherentCoeff α n‖ ^ 2) 1 := by
    have hs' : HasSum (fun n : ℕ => ‖FockAttenuator.coherentCoeff α n‖ ^ 2)
        (Real.exp (-‖α‖ ^ 2 / 2) ^ 2 * Real.exp (‖α‖ ^ 2)) :=
      HasSum.congr_fun hs (fun n => by rw [hnorm]; ring)
    rwa [he] at hs'
  exact ⟨FockAttenuator.coherentCoeff α, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum.summable)⟩

noncomputable def FockAttenuator.coherentOperator (α : ℂ) : FockAttenuator.Operator :=
  InnerProductSpace.rankOne ℂ (FockAttenuator.coherent α) (FockAttenuator.coherent α)

/-- Pure Fock environment output via square root columns and the partial trace over the environment. -/
noncomputable def FockAttenuator.output
    (U : FockAttenuator.TwoModeSpace ≃ₗᵢ[ℂ] FockAttenuator.TwoModeSpace)
    (n : ℕ) (ρ : FockAttenuator.Operator) : FockAttenuator.Operator := by
  letI : Nontrivial (lp (fun _ : ℕ => ℂ) 2) := ⟨⟨lp.single 2 0 1, 0, by
    intro h
    have hc := congrArg (fun v : lp (fun _ : ℕ => ℂ) 2 => v 0) h
    simpa [lp.single_apply] using hc⟩⟩
  letI : IsometricContinuousFunctionalCalculus ℝ
      ((lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus
  -- Use the restriction of the complex scalar action required by the real CFC.
  letI : Module ℝ FockAttenuator.Operator :=
    Module.complexToReal FockAttenuator.Operator
  letI := IsScalarTower.complexToReal
    (M := FockAttenuator.Operator) (E := FockAttenuator.Operator)
  letI := SMulCommClass.complexToReal
    (M := FockAttenuator.Operator) (E := FockAttenuator.Operator)
  letI : NonUnitalIsometricContinuousFunctionalCalculus ℝ
      ((lp (fun _ : ℕ => ℂ) 2) →L[ℂ] (lp (fun _ : ℕ => ℂ) 2)) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus
  let outputColumn (q : ℕ × ℕ) : FockAttenuator.FockSpace :=
    (U (FockAttenuator.tensor (CFC.sqrt ρ (FockAttenuator.fock q.1))
      (FockAttenuator.fock n))) q.2
  exact ∑' q, InnerProductSpace.rankOne ℂ (outputColumn q) (outputColumn q)

/-- Extended output entropy as the infimum of diagonal entropies over complete orthonormal bases. -/
noncomputable def FockAttenuator.entropy (T : FockAttenuator.Operator) : ℝ≥0∞ :=
  ⨅ b : HilbertBasis ℕ ℂ FockAttenuator.FockSpace,
    ∑' n : ℕ, ENNReal.ofReal (Real.negMulLog ((inner ℂ (b n) (T (b n))).re))

/-- Conjecture One of Van Herstraeten, Guha and Cerf for pure Fock environments. -/
def wishpool_target_prop : Prop :=
  ∀ (η : ℝ) (_ : η ∈ Set.Icc (0 : ℝ) 1),
    ∃ U : FockAttenuator.TwoModeSpace ≃ₗᵢ[ℂ] FockAttenuator.TwoModeSpace,
      FockAttenuator.IsBeamSplitter η U ∧
        ∀ n : ℕ, ∃ α : ℂ,
          ∀ ρ : FockAttenuator.Operator, FockAttenuator.IsDensity ρ →
            FockAttenuator.entropy
                (FockAttenuator.output U n (FockAttenuator.coherentOperator α)) ≤
              FockAttenuator.entropy (FockAttenuator.output U n ρ)
