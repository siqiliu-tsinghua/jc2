module

public import J2.TwinFour.LightSheets

/-! # The light sheets bound all coefficients in the second coordinate -/

@[expose] public section
noncomputable section
namespace J2.TwinFour
open Polynomial Residue TwoRoots

variable {K : Type*} [Field K] {P Q T U V W A B L M N : Plane K}
    {a b s t c d e l p r J : K} {f g h G : K[X]} {i j k m n : ℕ}
    {σ τ : Plane K →+* RatPlane K}

namespace Atlas
variable (q : Atlas K)

def swap (P : Plane K) := subst (y K) (x K) P

theorem swapped (P : Plane K) (i : ℕ) : coeffX (swap P) i = slice P i := by
  simp [swap,coeffX,subst_subst]

theorem swap_bound : Bound (axis 0) (swap P) m ↔ Bound (axis 1) P m := by
  constructor
  · intro h
    apply horizontal_bound
    intro j hj
    rw [← swapped,h.coeffX_zero hj]
  intro h
  apply bound_of_coeffX
  intro j hj
  rw [swapped,h.slice_zero hj]

theorem swap_form (P Q : Plane K) :
    form q.H q.Z q.R (swap P) (swap Q) = form q.Z q.H q.R P Q := by
  simp only [form,swap,subst_subst,subst_x,subst_y]

theorem light_bounds [CharZero K]
    (hp : Limited (1+n) (q.light (y K) (form q.Z q.H q.R P Q)))
    (hq : Limited (1+n) (q.flip.light (y K) (form q.Z q.H q.R P Q))) :
    Bound (axis 1) P (↑(1+n:ℕ)) ∧ Bound (axis 1) Q n := by
  rw [← swap_form] at hp hq
  obtain ⟨h₁,h₂⟩ := q.light_sheets.bound hp hq
  exact ⟨swap_bound.mp h₁,swap_bound.mp h₂⟩

theorem slice_bound (hp : Bound (axis 0) P m) (i : ℕ) : (slice P i).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [slice_coeff,← coeffX_coeff,hp.coeffX_zero (by omega),coeff_zero]

theorem coeff_bound (hp : Bound (axis 1) P m) (i : ℕ) : (coeffX P i).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeffX_coeff,← slice_coeff,hp.slice_zero (by omega),coeff_zero]

theorem light_top (hp : Bound (axis 1) P (↑(1+n:ℕ))) (hq : Bound (axis 1) Q n) :
    Pole (1+n) (q.light (y K) (form q.Z q.H q.R P Q))
      (q.leading^(1+n)*(slice P (1+n)+slice Q n).comp (X*C q.gap)) := by
  have hz := q.Z_pole (y K)
  rw [border_y] at hz
  have ha := (q.H_pole (y K)).specialize hz (swap_bound.mpr hp)
  have hb := (q.R_pole (y K)).mul ((q.H_pole (y K)).specialize hz (swap_bound.mpr hq))
  have ht := ha.add hb
  rw [← swap_form,form,map_add,map_mul,map_subst,map_subst,q.light_sheet.const]
  rw [swapped,swapped] at ht
  convert ht using 1
  rw [add_comp,pow_add,pow_one]
  ring

theorem exact_degree (hx : Bound (axis 0) P (↑(i+1:ℕ))) (hy : Bound (axis 0) Q i)
    (hp : Bound (axis 1) P (↑(1+n:ℕ))) (hq : Bound (axis 1) Q n)
    (hh : Pole (1+n) (q.light (y K) (form q.Z q.H q.R P Q)) f)
    (hd : f.natDegree = i+1) :
    (coeffX P (i+1)).natDegree = 1+n := by
  have he := hh.unique (q.light_top hp hq)
  refine le_antisymm (coeff_bound hp _) ?_
  by_contra! hn
  have hs : (slice P (1+n)).natDegree ≤ i := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [slice_coeff,← coeffX_coeff]
    by_cases hv : j = i+1
    · rw [hv];exact coeff_eq_zero_of_natDegree_lt hn
    rw [hx.coeffX_zero (by omega),coeff_zero]
  have hh' := natDegree_add_le_of_degree_le hs (slice_bound hy n)
  have hv : q.leading = C (-(q.left*q.gap)) := by rw [map_neg,map_mul,leading]
  rw [he,hv,← map_pow,natDegree_C_mul
    (pow_ne_zero _ (neg_ne_zero.mpr (mul_ne_zero q.left_ne q.gap_ne))),
    natDegree_comp,mul_comm X,natDegree_C_mul_X _ q.gap_ne,mul_one] at hd
  omega

/-- P is the polynomial component, Q the coefficient of R. -/
structure Box (P Q : Plane K) (m n : ℕ) : Prop where
  first : Bound (axis 0) P (↑(m+2:ℕ))
  second : Bound (axis 0) Q m
  high : Bound (axis 1) P (↑(1+n:ℕ))
  low : Bound (axis 1) Q n
  top : (coeffX P (m+2)).natDegree = 1+n

theorem box [CharZero K] (hp : Bound (axis 0) P (↑(m+2:ℕ))) (hq : Bound (axis 0) Q m)
    (hl : Pole (1+n) (q.light (y K) (form q.Z q.H q.R P Q)) f)
    (hr : Limited (1+n) (q.flip.light (y K) (form q.Z q.H q.R P Q)))
    (hd : f.natDegree = m+2) : Box P Q m n := by
  obtain ⟨ha,hb⟩ := q.light_bounds hl.bound hr
  exact ⟨hp,hq,ha,hb,q.exact_degree (i := m+1) hp (hq.mono (by omega)) ha hb hl hd⟩

variable {q}

theorem boxes [CharZero K] (h : q.Sector P Q f J) (h' : q.flip.Sector P Q f J)
    (hp : back 36 P = form q.Z q.H q.R U V) (hq : back 54 Q = form q.Z q.H q.R A B) :
    Box U V 0 7 ∧ Box A B 1 11 := by
  obtain ⟨⟨hu,hv⟩,⟨ha,hb⟩⟩ := degrees h h' hp hq
  have hu' := q.output (n := 2) h.hp h.rows.left
  have hv' := (q.flip.output (n := 2) h'.hp h'.rows.left).bound
  have ha' := q.output (n := 3) h.hq h.rows.right
  have hb' := (q.flip.output (n := 3) h'.hq h'.rows.right).bound
  rw [hp] at hu' hv'
  rw [hq] at ha' hb'
  exact ⟨q.box hu hv hu' hv' h.rows.first,q.box ha hb ha' hb' h.rows.second⟩

end Atlas

end J2.TwinFour
