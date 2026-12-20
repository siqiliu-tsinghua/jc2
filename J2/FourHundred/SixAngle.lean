module

public import J2.TwoHundred.Normalized
import J2.Poles.Forced

/-! # Cubic residue law at a simple terminal point of type five to eight -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Six
open Polynomial Residue TwoHundred

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b c l m t v L : K} {A B R f : K[X]} {P Q : Plane K} {z J α β : K}

omit [IsAlgClosed K] in
theorem scalar (hl : l ≠ 0)
    (h₈ : 32*a*m-20*l*b = 0) (h₄ : 12*a*b-40*l*c = 0) (h₀ : -8*a*c = L)
    (q₈ : m = l*t) (q₄ : b-v*l = a*t) : 160*v^3*l^4 = -9*L*m^2 := by
  have he : 5*l^2*v = 3*a*m := by linear_combination -5*l*q₄-h₈/4+5*a*q₈
  have hf : 25*l^2*L = -96*a^3*m := by linear_combination -25*l^2*h₀+5*a*l*h₄+3*a^2*h₈
  apply mul_left_cancel₀ (pow_ne_zero 2 hl)
  have hh := congrArg (fun x : K => x^3) he
  linear_combination 32/25*hh+9*m^2/25*hf

omit [IsAlgClosed K] in
theorem angle (ha : A.natDegree = 5) (hb : B.natDegree = 8)
    (hA : ∀ i ≤ 5, ¬ 4 ∣ 5-i → A.coeff i = 0)
    (hB : ∀ i ≤ 8, ¬ 4 ∣ 8-i → B.coeff i = 0)
    (he : 5*A*derivative B-8*derivative A*B = C L)
    (hd : R.degree < 5) (hr : R.coeff 4 = v*A.coeff 5) (hdv : A ∣ B-R) :
    160*v^3*A.coeff 5^4 = -9*L*B.coeff 8^2 := by
  obtain ⟨T,hT⟩ := hdv
  have hn : A ≠ 0 := by rintro rfl; rw [natDegree_zero] at ha; contradiction
  have h₅ : A.coeff 5 ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hR : R.natDegree < 5 := by
    by_cases hz : R = 0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mpr hd
  have ht : T.natDegree ≤ 3 := by
    by_cases hz : T = 0
    · simp [hz]
    have hu := natDegree_sub_le B R
    rw [hT,natDegree_mul hn hz,ha,hb] at hu
    omega
  have ht' (i : ℕ) (hi : 3 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  have ha' (i : ℕ) (hi : 5 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hb' (i : ℕ) (hi : 8 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have r₈ : R.coeff 8 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e₈ := congrArg (fun p : K[X] => p.coeff 8) he
  have e₄ := congrArg (fun p : K[X] => p.coeff 4) he
  have e₀ := congrArg (fun p : K[X] => p.coeff 0) he
  have q₈ := congrArg (fun p : K[X] => p.coeff 8) hT
  have q₄ := congrArg (fun p : K[X] => p.coeff 4) hT
  norm_num [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₈ e₄ e₀ q₈ q₄
  simp (disch := decide) only [hA,hB,ha',hb',ht',r₈,hr,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    at e₈ e₄ e₀ q₈ q₄
  apply scalar (a := A.coeff 1) (b := B.coeff 4) (c := B.coeff 0) (t := T.coeff 3) h₅
  · linear_combination e₈
  · linear_combination e₄
  · linear_combination e₀
  · linear_combination q₈
  · linear_combination q₄

theorem contribution (h : Chart (center z P) (center z Q) 5 8 2 5 1)
    (hp : border P = C α*f^5) (hq : border Q = C β*f^8)
    (hj : localJac (↑(5*2:ℕ)) (↑(8*2:ℕ)) P Q = MvPolynomial.C J*x K^((5+8)*2-5))
    (hz : f.rootMultiplicity z = 1) (hv : Value (center z P) (center z Q) 5 160 7 v) :
    160*α^4*v^3*(eval z (derivative f))^4 = -(36*J)*β^2 := by
  obtain ⟨U,V,path,h',t⟩ := h.forced (a := 7) (b := 4)
    (by decide +kernel) (by decide) rfl
  have hj' : localJac (↑(5*2:ℕ)) (↑(8*2:ℕ)) (center z P) (center z Q) =
      MvPolynomial.C J*x K^((5+8)*2-5) := by
    rw [center,localJac_subst_y,hj]
    simp [y]
  have he := t.end_eqn (D := 2) (d := 1) (path.keep hj') (by decide) (by decide) (by decide)
  have ha := h'.first.column_degree t.ap t.bp t.first
  have hb := h'.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hd,hr,hdv⟩ := (hv.shifts (by decide) path).leading (n := 8*1)
    (by decide) t.ap t.bp t.first t.second (by decide) (by decide) ha
  have h₀ := angle (A := initialCol U 7 4 (5*1)) (B := initialCol V 7 4 (8*1)) ha hb
    (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    (L := 4*J) (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using he) hd hr hdv
  obtain ⟨ha',hn⟩ := simple_top hp hz
  have hb' := (simple_top hq hz).1
  change (border (center z P)).coeff (5*1) = _ at ha'
  change (border (center z Q)).coeff (8*1) = _ at hb'
  change 160*v^3*(initialCol U 7 4 (5*1)).coeff (5*1)^4 =
    -9*(4*J)*(initialCol V 7 4 (8*1)).coeff (8*1)^2 at h₀
  rw [t.first.initial_top t.bp,t.second.initial_top t.bp,path.border_eq.1,path.border_eq.2,
    ha',hb'] at h₀
  apply mul_left_cancel₀ (pow_ne_zero 16 hn)
  linear_combination h₀

end J2.FourHundred.Six
