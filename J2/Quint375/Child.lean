module

public import J2.ThreeTwentyThree.Quint
public import J2.Cluster.Forced
public import J2.Residue.GridCarry
public import J2.Residue.Descend

/-! # The second fourth-root coefficient at the central quintuple root -/

@[expose] public section
noncomputable section
namespace J2.Quint375
open Polynomial Residue Poles
open scoped Classical

open Cluster
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V H : Plane K} {f : Polynomial K} {u J z a : K}

def weight (z a : K) := (MvPolynomial.C z+x K^6*y K)*(y K-MvPolynomial.C a*x K)^2

omit [CharZero K] [IsAlgClosed K] in
theorem test_weight (z a : K) (T : Plane K) :
    ∃ W, test 25 4 0 a (zoom 25 4 (x K^(8-2)*T)) (weight z a) =
      x K^50*W ∧ border W = C z*X^2 := by
  let S := y K+x K^7*zoom 25 4 T
  let B := MvPolynomial.C a*x K^4+x K^25*S
  have hy : test 25 4 0 a (zoom 25 4 (x K^(8-2)*T)) (y K) = B := by
    simp only [test,subst_y,B,S,map_zero,map_mul,map_pow,zoom,subst_x]
    ring
  refine ⟨(MvPolynomial.C z+(x K^4)^6*B)*S^2,?_,?_⟩
  · have hx : test 25 4 0 a (zoom 25 4 (x K^(8-2)*T)) (x K) = x K^4 := subst_x _ _
    have hc (b : K) : test 25 4 0 a (zoom 25 4 (x K^(8-2)*T)) (MvPolynomial.C b) =
        MvPolynomial.C b := subst_C _ _ _
    generalize zoom 25 4 (x K^(8-2)*T) = Z at hy hx hc ⊢
    simp only [weight,map_mul,map_add,map_pow,map_sub,hy,hx,hc]
    rw [show B-MvPolynomial.C a*x K^4 = x K^25*S by unfold B; abel,mul_pow,← pow_mul]
    ring
  simp [S]

theorem quint (h : Chart P Q 4 5 33 22 5)
    (hp : Grid P 6 7 (-288)) (hq : Grid Q 6 7 (-360))
    (ha : (border P).coeff 20 = u^4) (hb : (border Q).coeff 25 = u^5)
    (hz : z ≠ 0) (hv : ∀ a, Value P (weight z a*Q) 20 480 50 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := h.forced_grid h.parent_index hp hq
    (by decide +kernel) (by decide : Nat.Coprime 25 4) rfl
  obtain ⟨J,hn,hj⟩ := h'.equation
  have he := t.end_eqn hj (d := 7) rfl (by decide) rfl
  have hf : EndForm 4 5 5 4 (initialCol U 25 4 (4*5)) (initialCol V 25 4 (5*5)) u
      ((↑(4:ℕ):K)*J/7) := by
    refine ⟨h'.first.column_degree t.ap t.bp t.first,h'.second.column_degree t.ap t.bp t.second,
      (t.first.initial_top t.bp).trans ?_,(t.second.initial_top t.bp).trans ?_,
      fun _ => t.first.initial_gap t.coprime,fun _ => t.second.initial_gap t.coprime,?_⟩
    · rw [path.border_eq.1]; exact ha
    · rw [path.border_eq.2]; exact hb
    simpa using he
  obtain ⟨a,T,ht⟩ := path.grid_carry h hp (d := 8) (by decide) (by intro n hn he; omega)
  have hc : Carry (center 0 P) (center 0 Q) U V a (x K^(8-2)*T) := by
    simp only [center,map_zero,add_zero,subst_id]
    intro G m N i v hm hw
    simpa only [pow_one] using @ht 1 1 G m N i v hm (by simpa only [pow_one] using hw)
  have h₁ : Value (center 0 P) (center 0 (weight z a*Q)) 20 480 50 0 := by
    simpa [center] using hv a
  obtain ⟨W,hW,hb'⟩ := test_weight z a T
  obtain ⟨M,hd,hr,hdiv⟩ := hc.leading h₁ (by decide) t.ap t.bp t.first t.second
    hW rfl (by decide) hf.da
  rw [hb',mul_assoc] at hdiv
  apply ThreeTwentyThree.Quint.leading hf (by norm_num [hn]) (R := C z⁻¹*M)
  · apply lt_of_le_of_lt (degree_mul_le _ _)
    rwa [degree_C (inv_ne_zero hz),zero_add]
  · rw [coeff_C_mul,hr,zero_mul,mul_zero]
  have hh := dvd_mul_of_dvd_right hdiv (C z⁻¹)
  rwa [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hh

end J2.Quint375
