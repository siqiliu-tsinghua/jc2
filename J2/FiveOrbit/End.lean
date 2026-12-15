module

public import J2.FiveOrbit.Critical
public import J2.Residue.UnitLeading

/-! # The lifted square contradicts the simple terminal cubic at slope five thirds -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}
variable {k r s : ℕ}

omit [IsAlgClosed K] in
theorem middle {A B : K[X]} (h : EndForm 3 4 1 3 A B u v) (hu : u ≠ 0) (hv : v ≠ 0) :
    (A^2).coeff 3 ≠ 0 := by
  have hb : B.coeff 0 = 0 := h.second _ (by decide) (by decide)
  have ha : A.coeff 0 ≠ 0 := by
    intro ha
    rw [coeff_zero_eq_eval_zero] at ha hb
    have hh := congrArg (eval 0) h.eqn
    simp [ha,hb] at hh
    exact hv hh.symm
  have h₁ : A.coeff 1 = 0 := h.first _ (by decide) (by decide)
  have h₃ : A.coeff 3 = u^3 := h.leadA
  rw [sq,coeff_product]
  norm_num [Finset.sum_range_succ,h₃,h₁]
  rw [mul_comm (u^3),← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero ha (pow_ne_zero _ hu))

theorem satellite (g : Chart U V 3 4 4 18 1) (t : Tie U V 3 4 1 5 3)
    (h : EndForm 3 4 1 3 (initialCol U 5 3 3) (initialCol V 5 3 4) u v)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : (border W).eval 0 ≠ 0)
    (hd : x K^6 ∣ W*U^2-T^3) : False := by
  have hs : Starts W 0 :=
    ⟨fun hz => hw (by rw [hz,eval_zero]),xt_zero hw⟩
  have hb : Bound (inward ↑(5:ℕ) ↑(3:ℕ)) W (-((↑(5:ℕ):ℤ)*↑(0:ℕ))) := nonpos W 5 3
  obtain ⟨h₁,h₂⟩ := hb.initial_mul (t.first.inward_power 2)
  have ht : initialCol W 5 3 0 = C ((border W).eval 0) := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (initial_unit (z := 0) W (by decide : 0 < 5) (by decide : 0 < 3))
  have hp : Shifts 1 1 1 1 (center 0 (W*U^2)) V (W*U^2) V := by
    simp only [center,map_zero,add_zero,subst_id]
    exact .refl
  have he := hp.vanish (m := 2) (i := 3) hd (hs.mul (g.first.pow 2)) h₁
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (initialCol _ 5 3 (0+2*(3*1))).coeff 3 = 0 at he
  rw [h₂,ht,t.first.initial_power,coeff_C_mul] at he
  exact mul_ne_zero hw (middle h hu hv) he

theorem Stage.clash (h : Stage P Q f J) (hd : x K^6 ∣ y K^9*P^2-T^3) : False := by
  obtain ⟨z,hz⟩ := h.simple
  have hn : z ≠ 0 := by intro he; rw [he,h.root] at hz; omega
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced (a := 5) (b := 3)
    (by decide +kernel) (by decide) rfl
  obtain ⟨F,hF,hn'⟩ := order_factor h.ne z
  rw [hz] at hF
  have hj : localJac 12 16 (center z P) (center z Q) = MvPolynomial.C J*x K^10 := by
    rw [center,localJac_subst_y,h.equation]; simp [y]
  have he := t.endForm g path h.first h.second hj hF (d := 7) rfl (by decide) rfl
  obtain ⟨d,rfl,rfl⟩ := Sixfold.linear path t (by decide)
  apply satellite g t he hn' (div_ne_zero (mul_ne_zero (by norm_num) h.jn) (by norm_num))
    (W := tilt d (center z (y K^9))) (T := tilt d (center z T))
  · rw [border_tilt,border_center,eval_comp]; simp [hn]
  simpa only [tilt,center,map_pow,map_mul,map_sub,subst_x] using map_dvd (tilt d)
    (map_dvd (center z) hd)

theorem twentySecond (h : Branch P Q H z 72 3 4 60 12 6 1 12 5 8) : False := by
  obtain ⟨U,V,R,f,L,J,a,b,h'⟩ := input h
  obtain ⟨g,I,hs⟩ := h'.stage
  obtain ⟨T,hT⟩ := h'.second_lift hs
  exact hs.clash hT

end J2.FiveOrbit
