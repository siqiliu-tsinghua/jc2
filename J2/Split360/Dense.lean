module

public import J2.Split360.Horizon

/-! # A congruence tying the invariant coefficients at both dense places -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Cluster

omit [CharZero K] [IsAlgClosed K] in
theorem factor {p : K[X]} (h : X^n ∣ p) :
    ∃ g, p = X^n*g ∧ p.coeff n = g.eval 0 := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g,rfl,by rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]⟩

omit [CharZero K] [IsAlgClosed K] in
theorem dense (h : Bound (inward ↑(2:ℕ) ↑(5:ℕ)) P (-((↑(2:ℕ):ℤ)*↑(3*35:ℕ))))
    (he : initialCol P 2 5 (3*35) = C a*expand K 5 ((X+C b)^21)) :
    X^205 ∣ Z P ∧ X^410 ∣ U4 P ∧ X^411 ∣ 21*U4 P-Z P^2 := by
  obtain ⟨A,h₀,hA⟩ := factor (orders (l := 105) (i := 0) h (by decide))
  obtain ⟨B,h₁,_⟩ := factor (orders (l := 103) (i := 1) h (by decide))
  obtain ⟨D,h₂,hD⟩ := factor (orders (l := 100) (i := 2) h (by decide))
  obtain ⟨E,h₃,_⟩ := factor (orders (l := 98) (i := 3) h (by decide))
  obtain ⟨F,h₄,hF⟩ := factor (orders (l := 95) (i := 4) h (by decide))
  rw [leading (k := 21) h he rfl rfl] at hA
  rw [leading (k := 20) h he rfl rfl] at hD
  rw [leading (k := 19) h he rfl rfl] at hF
  norm_num [show Nat.choose 21 19 = 210 by decide] at hA hD hF
  let H := 45*A*D-22*X*B^2
  let L := 10125*A^3*F-9450*X*A^2*B*E-4725*A^2*D^2+9135*X*A*B^2*D-2233*X^2*B^4
  have hZ : Z P = X^205*H := by rw [Z,quad,h₀,h₁,h₂]; unfold H; ring
  have hU : U4 P = X^410*L := by rw [U4,fourth,h₀,h₁,h₂,h₃,h₄]; unfold L; ring
  refine ⟨⟨H,hZ⟩,⟨L,hU⟩,?_⟩
  have hp : X ∣ 21*L-H^2 := by
    rw [X_dvd_iff]
    norm_num [H,L,coeff_zero_eq_eval_zero,← hA,← hD,← hF]
    ring
  rw [hZ,hU,show 411 = 410+1 by decide,pow_succ]
  convert mul_dvd_mul_left (X^410) hp using 1
  ring

theorem atDense (h : Face 3 4 15 1 75 P Q f J) (he : f.rootMultiplicity e = 5)
    (ht : f.rootMultiplicity t = 35) :
    X^205 ∣ (Z P).comp (X+C t) ∧ X^410 ∣ (U4 P).comp (X+C t) ∧
    X^411 ∣ (21*U4 P-Z P^2).comp (X+C t) := by
  obtain ⟨H,L,tie,_,sp,_,ho,hl⟩ := unique_split (h.chart ht (by decide))
    (parent_of_order (n := 5) h.left.le h.monic.ne_zero h.first (w := e) (by rw [he]) _)
    (by decide) choices15 (by decide)
  obtain ⟨hm,_,⟨a,_,ha⟩,_⟩ := sp.normalized tie
  obtain ⟨b,hb⟩ := orbit hm ho hl
  rw [hb] at ha
  obtain ⟨h₁,h₂,h₃⟩ := dense tie.first ha
  rw [(centered P t).1] at h₁ h₃
  rw [(centered P t).2] at h₂ h₃
  exact ⟨h₁,h₂,by simpa [sub_comp,pow_comp,mul_comp,ofNat_comp] using h₃⟩

end J2.Split360
