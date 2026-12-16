module

public import J2.PureSevens.Cubic

/-! # All twenty-five ordered pairs fail the homogeneous cubic at 5189 -/

@[expose] public section
noncomputable section
namespace J2.PureSevens
open Check Good IsLocalRing OneSixtyEight.Seven TwoTwentyEight TwoTwentyEight.Angular

variable {K : Type*} [Field K] {a b c d x y z : K} {σ τ : ℕ → K}

def form {R : Type*} [CommRing R] (x y : R) :=
  155568095557812224*x^3 - 82107988011700512787064832*x^2*y +
  13808575008174032742375865442574915*x*y^2 - 493582067044488163877973007634966150*y^3

def cross (σ τ : ℕ → K) := (value σ 101*value σ 197)^4*value τ 257^17

def pair (i j : Fin 5) : ZMod 5189 :=
  ((mark i).p7*(mark i).q10:ZMod 5189)^4 * (mark j).z^17

set_option maxHeartbeats 700000 in
theorem no_pair : ∀ i j, form (pair i j^2+pair j i^2) (pair i j*pair j i) ≠ 0 := by
  decide +kernel

variable {O : ValuationSubring K} {u v : ResidueField O}

theorem form_red (hu : Red O x u) (hv : Red O y v) : Red O (form x y) (form u v) := by
  have h₁ := (Red.nat O 155568095557812224).mul (hu.pow 3)
  have h₂ := ((Red.nat O 82107988011700512787064832).mul (hu.pow 2)).mul hv
  have h₃ := ((Red.nat O 13808575008174032742375865442574915).mul hu).mul (hv.pow 2)
  have h₄ := (Red.nat O 493582067044488163877973007634966150).mul (hv.pow 3)
  simpa [form] using (((h₁.sub h₂).add h₃).sub h₄)

theorem separated [CharP (ResidueField O) 5189] {i j : Fin 5}
    (h : Read O σ i) (g : Read O τ j) :
    form (cross σ τ^2+cross τ σ^2) (cross σ τ*cross τ σ) ≠ 0 := by
  have hx := ((h.p7.mul h.q10).pow 4).mul (g.z.pow 17)
  have hy := ((g.p7.mul g.q10).pow 4).mul (h.z.pow 17)
  apply (form_red ((hx.pow 2).add (hy.pow 2)) (hx.mul hy)).ne
  let : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩
  let φ := ZMod.castHom (dvd_refl 5189) (ResidueField O)
  have hf := φ.injective.ne (no_pair i j)
  simp only [pair,form,map_mul,map_add,map_sub,map_pow,map_ofNat,map_natCast,map_zero] at hf
  exact hf

theorem ratio (ha : a ≠ 0) (hb : b ≠ 0) (h : a*b*z = a^2+b^2)
    (he : a*x = b*y) : x*y*z = x^2+y^2 := by
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  linear_combination x*y*h+(a*y-b*x)*he

theorem distinct [CharZero K] (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a*b*z = a^2+b^2) (he : target z = 0)
    (hs : Frame σ) (hs' : value σ 257 = value σ 263)
    (ht : Frame τ) (ht' : value τ 257 = value τ 263)
    (hc : a*cross σ τ = b*cross τ σ) : False := by
  obtain ⟨O,hO⟩ := over_prime K ClockSystem.split_prime
  obtain ⟨_,hi⟩ := marks O hs hs'
  obtain ⟨_,hj⟩ := marks O ht ht'
  apply separated hi hj
  rw [← ratio ha hb h hc]
  unfold form
  unfold target at he
  linear_combination (cross σ τ*cross τ σ)^3*he

end J2.PureSevens
