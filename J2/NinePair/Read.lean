module

public import J2.NinePair.Input
public import J2.GD.Jet.Amplitude
public import J2.Ninefold.Root

/-! # The exact defect and amplitude of a compressed ninefold corner -/

@[expose] public section
noncomputable section
namespace J2.NinePair
open Polynomial GD Residue Ninefold

variable {K : Type*} [Field K] {P Q H R U V : Plane K} {a b z v u J t : K}
    {f g L A B T : K[X]} {m n i j d : ℕ}
open scoped Classical

def defect {R : Type*} [CommRing R] (F G : R[X]) : R := (F^3-G^2).coeff 22

theorem map_defect {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F G : R[X]) :
    φ (defect F G) = defect (F.map φ) (G.map φ) := by
  rw [defect,← coeff_map,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_pow,defect]

variable [CharZero K]

theorem defect_eq (h : Corner f g J) : 22*defect f g = J := by
  obtain ⟨T,hT⟩ := (show X^22 ∣ f^3-g^2 from dvd_sub_comm.mp h.jet.agree)
  have he : f*(X*derivative (f^3-g^2))-3*(X*derivative f)*(f^3-g^2) = g*(C J*X^22) := by
    rw [← h.eqn]
    norm_num [theta,GD.radial,derivative_pow,map_ofNat]
    ring
  rw [hT,derivative_mul,derivative_pow] at he
  have hh : f*(22*T+X*derivative T)-3*(X*derivative f)*T = g*C J := by
    apply mul_left_cancel₀ (pow_ne_zero 22 (X_ne_zero (R := K)))
    norm_num [map_ofNat] at he
    linear_combination he
  have hr := congrArg (eval 0) hh
  rw [defect,hT,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  simpa [h.left,h.right] using hr

/-- Compression retains both the source of the angular bracket and
the exact fifth coefficient of every representative of the quotient. -/
theorem Signal.read (h : Signal u J v) (hj : J ≠ 0) :
    u ≠ 0 ∧ ∃ f g : K[X], Corner f g (J/u^5) ∧
      ∀ l, Agree 6 g (f*l) → v = u*l.coeff 5 := by
  obtain ⟨A,B,T,h,hT,ht,hd⟩ := h
  obtain ⟨f,g,t⟩ := h.compress (by norm_num [hj]) (by decide) (by decide)
    (by decide) (q := 22) rfl
  have hu := t.unit
  have he := t.small.bracket t.large (pow_ne_zero _ hu) (pow_ne_zero _ hu) t.bp
    t.da.le t.db.le (by decide : 3*(2*9) = 2*(3*9)) (s := 22) rfl t.eqn
  have he' : (2*J)/(u^2*u^3*↑(2:ℕ)) = J/u^5 := by
    norm_num
    field_simp
  rw [he'] at he
  refine ⟨hu,f,g,⟨?_,?_,?_,?_,div_ne_zero hj (pow_ne_zero _ hu),he⟩,?_⟩
  · have := t.small.low; omega
  · have := t.large.low; omega
  · exact (coeff_zero_eq_eval_zero _).symm.trans t.small.base
  · exact (coeff_zero_eq_eval_zero _).symm.trans t.large.base
  intro l hl
  have hr : Amplitude A B v := by
    refine ⟨T,?_,?_,hd⟩
    · rw [h.da]
      by_cases h₀ : T = 0
      · rw [h₀,natDegree_zero]; decide
      exact (natDegree_lt_iff_degree_lt h₀).mpr (by simpa using hT)
    rw [← coeff_natDegree,h.da]
    exact ht
  rw [hr.compressed t.da t.db.le (by decide) (by decide : 0 < 5) rfl
    t.bp (pow_ne_zero _ hu) t.small.eqn t.large.eqn hl]
  field_simp

end J2.NinePair
