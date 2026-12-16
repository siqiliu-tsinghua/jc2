module

public import J2.OrbitNines.Input
public import J2.Sixteen.Nine
public import J2.PowerTrace.Budget
public import J2.Residue.UnitLeading
public import J2.Residue.ReadZoom

/-! # The two nonzero diagonal coefficients at each of three ninth-order positions -/

@[expose] public section
noncomputable section
namespace J2.OrbitNines
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H U V G D : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]}
    {m n i j l k r s d E : ℕ}
open scoped Classical

theorem weighted (h : Tie (center z P) (center z Q) 2 3 9 3 2)
    (hf : f = (X-C z)^l*g) :
    Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) (center z (vertical f*Q)) (-((↑(3:ℕ):ℤ)*↑(l+27:ℕ))) ∧
    initialCol (center z (vertical f*Q)) 3 2 (l+27) =
      C (g.eval z)*(X^l*initialCol (center z Q) 3 2 27) := by
  rw [hf,map_mul vertical,map_pow vertical,map_sub vertical,vertical_X,vertical_C,map_mul,map_mul,map_pow,
    show center z (y K-MvPolynomial.C z) = y K by simp [center],mul_assoc]
  have hz : Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) (center z (vertical g)) (-((↑(3:ℕ):ℤ)*↑(0:ℕ))) :=
    by simpa using nonpos (center z (vertical g)) 3 2
  obtain ⟨hb,he⟩ := hz.initial_mul h.second
  rw [zero_add] at hb he
  have hx := MomentOrder.y_lead K 3 2 l
  obtain ⟨hc,ht⟩ := hx.1.initial_mul hb
  exact ⟨hc,by rw [ht,he,hx.2,initial_unit _ (by decide) (by decide),border_vertical]; ring⟩

theorem early (h : Tie (center z P) (center z Q) 2 3 9 3 2)
    (hf : (X-C z)^l ∣ f) (hl : l ≤ 4)
    (hv : Value (center z P) (center z (vertical f*Q)) 18 100 i v)
    (hi : 2*i < 30+3*l) : v = 0 := by
  by_contra hn
  obtain ⟨g,hg⟩ := hf
  have hh := (weighted h hg).1
  rw [← Nat.cast_mul] at hh
  have := hv.zoom_min hn (by decide) h.ap h.bp h.first (Dvd.intro _ (zoom_eq hh).symm)
    (by omega)
  omega

variable [CharZero K] {p : Fin 3 → K}

theorem visible (h : Model P Q R f J p) (j : Fin 3)
    (hf : A = (X-C (p j))^l*g) (hg : g.eval (p j) ≠ 0) (hl : l = 0 ∨ l = 2)
    (hv : Value (center (p j) P) (center (p j) (vertical A*Q)) 18 100 i 0)
    (hi : 2*i = 30+3*l) : False := by
  let t := h.tie j
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero (p j)
  rw [h.order j] at hF
  have hh := t.endForm (h.chart (h.order j) (by decide)) .refl h.first h.second
    (h.centered _) hF (d := 1) rfl (by decide) rfl
  obtain ⟨hb,he⟩ := weighted t hf
  obtain ⟨W,hW,hw,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first hb
    (by omega) (by omega) hh.da
  rw [he] at hdiv
  have hd : initialCol (center (p j) P) 3 2 18 ∣
      X^l*initialCol (center (p j) Q) 3 2 27-W*C (g.eval (p j))⁻¹ := by
    convert dvd_mul_of_dvd_left hdiv (C (g.eval (p j))⁻¹) using 1
    rw [sub_mul,mul_comm (C _),mul_assoc,← map_mul,mul_inv_cancel₀ hg,map_one,mul_one]
  have hd' : (W*C (g.eval (p j))⁻¹).degree < 18 := by
    rw [degree_mul_C (inv_ne_zero hg)]
    simpa using hW
  have hz : (W*C (g.eval (p j))⁻¹).coeff 17 = 0 := by rw [coeff_mul_C,hw,zero_mul,zero_mul]
  rcases hl with rfl|rfl
  · rw [pow_zero,one_mul] at hd
    exact TwoTen.Nine.fifth hh (by norm_num [h.jn]) hd' hd hz
  exact Sixteen.second hh (by norm_num [h.jn]) hd' hd hz

end J2.OrbitNines
