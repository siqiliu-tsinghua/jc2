module

public import J2.Twenty345.Integral
public import J2.Twenty345.Transport
public import J2.Twenty345.Weight

/-! # Removing the clock derivative from the power law before reduction -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A}

theorem part_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : Finset ι) (w : ι → R) (m : ι → ℕ) (k : ℕ) :
    (part s w m k).map φ = part s (φ ∘ w) m k := sites_map ..

theorem ConstantUnit.square_mul {V H : Polynomial A} (h : ConstantUnit V) (g : ConstantUnit H) :
    ConstantUnit (V^2*H) := by
  obtain ⟨b,hb,hb'⟩ := h
  obtain ⟨e,he,he'⟩ := g
  exact ⟨b^2*e,mul_ne_zero (pow_ne_zero _ hb) he,by
    rw [Polynomial.map_mul,Polynomial.map_pow,hb',he',map_mul,map_pow]⟩

theorem Patch.quotient [CharP (ResidueField A) 5] (h : Patch s x m u) (l : Law s x m B) :
    let f := part s x m
    ∃ H : Polynomial A, ∃ c : A, ConstantUnit H ∧ c ≠ 0 ∧
      ∀ i ∈ s, m i = 3 → u^2*(B.eval (x i)^7 * ((f 2)^4*f 1*H).eval (x i)) =
        c*((f 0)^2).eval (x i) := by
  obtain ⟨V,hV,hv⟩ := h.clock
  obtain ⟨H,c,hH,hc,he⟩ := l.values
  have h₇ : (7 : A) ≠ 0 := by
    have ht : IsUnit ((7:ℤ):A) := five_int (by decide)
    simpa only [Int.cast_ofNat] using ht.ne_zero
  refine ⟨V^2*H,7^2*c,hV.square_mul hH,mul_ne_zero (pow_ne_zero _ h₇) hc,?_⟩
  intro i hi hm
  have ha := he i hi hm
  rw [phase_triple h.upper x hi hm] at ha
  have hz : (part s x m 3).eval (x i) = 0 := sites_eval x (mem_fibre.mpr ⟨hi,hm⟩)
  have hh := hv i hi
  rw [← sites_derivative x hi,(factored x h.upper).1] at hh
  norm_num [derivative_mul,eval_mul,eval_add,hz,sign,hm] at hh
  simp only [eval_mul,eval_pow]
  rw [← ha]
  generalize (derivative (part s x m 3)).eval (x i) = p at *
  linear_combination -B.eval (x i)^7*(part s x m 2).eval (x i)^4*(part s x m 1).eval (x i)*
    H.eval (x i)*(7*(p*(part s x m 2).eval (x i)*(part s x m 1).eval (x i)*
    (part s x m 0).eval (x i))+u*V.eval (x i))*hh

/-- Normalize both sides by evaluation at one point, without dividing by
the scale of the signed equation. -/
theorem proportional_values {P Q : Polynomial A} {v : ι → A} {c : A}
    (ht : t.Nonempty) (hu : u ≠ 0)
    (hp : ∀ i ∈ t, IsUnit (P.eval (x i))) (hq : ∀ i ∈ t, IsUnit (Q.eval (x i)))
    (ha : ∀ i ∈ t, IsUnit (v i))
    (hh : ∀ i ∈ t, u*(v i^7*P.eval (x i)) = c*Q.eval (x i)) :
    ∃ k : A, IsUnit k ∧ ∀ i ∈ t, v i^7*P.eval (x i) = k*Q.eval (x i) := by
  obtain ⟨i,hi⟩ := ht
  obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp (hq i hi)
  have hk : c = u*(v i^7*P.eval (x i)*r) := by
    rw [← mul_assoc,hh i hi,mul_assoc,hr,mul_one]
  refine ⟨_,(((ha i hi).pow 7).mul (hp i hi)).mul (IsUnit.of_mul_eq_one _ (mul_comm .. |>.trans hr)),
    fun j hj => mul_left_cancel₀ hu ?_⟩
  rw [hh j hj,hk,mul_assoc]

end J2.Twenty345
