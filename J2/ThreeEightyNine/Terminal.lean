module

public import J2.ThreeEightyNine.Forms
public import J2.Poles.GroupMoments
public import J2.HundredEight.FourTerminal
public import J2.Residue.CarryPowers
public import J2.Residue.Linear
public import J2.Twin.Delay
import J2.Local.Change

/-! # Translated terminal columns and the first two possible residue indices -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

open Cluster

structure Column (P Q U V : Plane K) (z J u : K) : Prop where
  path : Shifts 5 7 4 3 (center z P) (center z Q) U V
  tie : Tie U V 5 7 3 8 5
  form : Shape (initialCol U 8 5 15) (initialCol V 8 5 21) u J

theorem terminal (h : Face 5 7 5 4 10 P Q f J) (hz : f.rootMultiplicity z = 3) :
    ∃ U V, Column P Q U V z J (amplitude f 3 z) := by
  obtain ⟨g,hg,hu⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  rw [amplitude_factor hg]
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (a := 8) (b := 5) (by decide +kernel) (by decide) rfl
  have hf := h'.first.column_degree t.ap t.bp t.first
  have hh := h'.second.column_degree t.ap t.bp t.second
  refine ⟨U,V,path,t,hu,h.jn,hf,hh,?_,?_,?_,?_,?_⟩
  · exact (t.first.initial_top t.bp).trans (by rw [path.border_eq.1,centered_top h.first hg])
  · exact (t.second.initial_top t.bp).trans (by rw [path.border_eq.2,centered_top h.second hg])
  · intro i h₀ h₅ h₁₀ h₁₅
    by_cases hi : i ≤ 15
    · apply t.first.column_gap
      omega
    exact coeff_eq_zero_of_natDegree_lt (hf.trans_lt (by omega))
  · intro i h₁ h₆ h₁₁ h₁₆ h₂₁
    by_cases hi : i ≤ 21
    · apply t.second.column_gap
      omega
    exact coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by omega))
  have he : localJac 5 7 (focus 8 5 15 U) (focus 8 5 21 V) = MvPolynomial.C (5*J) := by
    have hx := inward_source t.first t.second (path.keep (h.centered z))
    norm_num at hx
    rw [map_mul]
    exact hx
  have ht := congrArg border he
  rw [border_localJac,border_C] at ht
  rw [Triple364.cross]
  change X*((↑(5:ℤ):K[X])*border (focus 8 5 15 U)*derivative (border (focus 8 5 21 V))-
    (↑(7:ℤ):K[X])*derivative (border (focus 8 5 15 U))*border (focus 8 5 21 V)) = _
  linear_combination X*ht

omit [CharZero K] [IsAlgClosed K] in
theorem Column.carry (h : Column P Q U V z J u) :
    ∃ α T, Carry (center z (P^4)) (center z (Q^3)) (U^4) (V^3) α T := by
  obtain ⟨α,T,hm⟩ := h.path.carry_powers
  rw [map_pow,map_pow]
  exact ⟨α,T,hm 4 3⟩

abbrev Read (P Q : Plane K) (z : K) (G : Plane K) (i : ℕ) (v : K) :=
  Value (center z (P^4)) (center z (G*Q^3)) 60 220 i v

omit [CharZero K] [IsAlgClosed K] in
theorem Column.early (h : Column P Q U V z J u) (hi : i < 7) (hw : Read P Q z G i w) :
    w = 0 := by
  obtain ⟨α,T,hm⟩ := h.carry
  exact hm.early hw (by decide) h.tie.ap h.tie.bp (h.tie.first.inward_power 4)
    (h.tie.second.inward_power 3) (d := 0) (by simp) (by omega) (by decide)

omit [CharZero K] [IsAlgClosed K] in
theorem linear_test (z α : K) (T : Plane K) :
    test 8 5 z α T (vertical (X-C z)) =
      x K^5*(MvPolynomial.C α+x K^3*y K+x K^5*T) := by
  rw [map_sub,vertical_X,vertical_C,test,map_sub,subst_y,subst_C]
  norm_num
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem Column.seventh (h : Column P Q U V z J u) (hg : g.eval z = 0)
    (hw : Read P Q z (vertical g) 7 w) : w = 0 := by
  obtain ⟨α,T,hm⟩ := h.carry
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show g.IsRoot z from hg)
  refine hm.early hw (by decide) h.tie.ap h.tie.bp (h.tie.first.inward_power 4)
    (h.tie.second.inward_power 3) (d := 5) ?_ (by decide) (by decide)
  rw [hH,map_mul,map_mul,linear_test]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

omit [CharZero K] [IsAlgClosed K] in
theorem corrected (α : K) (T : Plane K) (hg : g.eval z = 0) :
    ∃ W, test 8 5 z α T (vertical g+MvPolynomial.C (-α*(derivative g).eval z)*x K) =
      x K^8*W ∧ border W = C ((derivative g).eval z)*X := by
  obtain ⟨H,hH⟩ := dvd_iff_isRoot.mpr (show g.IsRoot z from hg)
  have hd : (derivative g).eval z = H.eval z := by
    rw [hH,derivative_mul,derivative_sub,derivative_C,derivative_X]
    simp
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr (show (H-C (H.eval z)).IsRoot z by simp [IsRoot])
  have he : test 8 5 z α T (vertical H) - MvPolynomial.C (H.eval z) =
      x K^5*(MvPolynomial.C α+x K^3*y K+x K^5*T)*test 8 5 z α T (vertical R) := by
    rw [← linear_test]
    have hh := congrArg (fun t : K[X] => test 8 5 z α T (vertical t)) hR
    rw [map_sub,vertical_C,map_mul,map_sub,map_mul,show test 8 5 z α T (MvPolynomial.C (H.eval z)) =
      MvPolynomial.C (H.eval z) from subst_C ..] at hh
    exact hh
  refine ⟨(y K+x K^2*T)*test 8 5 z α T (vertical H)+
    MvPolynomial.C α*x K^2*(MvPolynomial.C α+x K^3*y K+x K^5*T)*test 8 5 z α T (vertical R),
    ?_,?_⟩
  · rw [hd,hH,map_add,map_mul,map_mul,map_mul,linear_test]
    rw [show test 8 5 z α T (MvPolynomial.C (-α*H.eval z)) = MvPolynomial.C (-α*H.eval z)
      from subst_C ..,show test 8 5 z α T (x K) = x K^5 from subst_x ..,map_mul,map_neg]
    linear_combination MvPolynomial.C α*x K^5*he
  rw [hd,map_add,map_mul,map_add,map_mul,map_pow,border_y,border_x,
    Twin.border_test (by decide) (by decide),border_vertical]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,
    map_mul,map_pow,border_x,mul_zero]
  rw [mul_comm]

omit [CharZero K] [IsAlgClosed K] in
theorem Column.eighth (h : Column P Q U V z J u)
    (h₇ : Value (center z (P^4)) (center z (Q^3)) 60 220 7 0)
    (hg : g.eval z = 0) (hw : Read P Q z (vertical g) 8 w)
    (hv : Amplitude ((initialCol U 8 5 15)^4) (X*(initialCol V 8 5 21)^3) v) :
    w = (derivative g).eval z*v := by
  obtain ⟨α,T,hm⟩ := h.carry
  let d := -α*(derivative g).eval z
  have hh := Value.add hw (h₇.pad d 1)
  have hr : Read P Q z (vertical g+MvPolynomial.C d*x K) 8 w := by
    rw [mul_zero,add_zero,pow_one] at hh
    unfold Read
    rw [add_mul,mul_assoc (MvPolynomial.C d),map_add,map_mul (center z) (MvPolynomial.C d),
      map_mul (center z) (x K),center]
    simpa only [center,subst_C,subst_x] using hh
  obtain ⟨L,hl,hL⟩ := corrected α (zoom 8 5 T) hg
  obtain ⟨R,hR,he,ht⟩ := hm.leading hr (by decide) h.tie.ap h.tie.bp
    (h.tie.first.inward_power 4) (h.tie.second.inward_power 3) hl rfl (by decide)
    (by rw [h.tie.first.initial_power,natDegree_pow,h.form.fd])
  rw [h.tie.first.initial_power] at he ht
  rw [h.tie.second.initial_power,hL,mul_assoc] at ht
  refine Amplitude.unique (A := (initialCol U 8 5 15)^4)
    ⟨R,?_,?_,ht⟩ (hv.scale _)
  · rw [natDegree_pow,h.form.fd]
    by_cases hn : R = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr hR
  · rw [leadingCoeff,natDegree_pow,h.form.fd]
    exact he

end J2.ThreeEightyNine.Triples
