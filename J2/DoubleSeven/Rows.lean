module

public import J2.DoubleSeven.Three
public import J2.DoubleSeven.Infinity

/-! # The four normalized rows of the cleared numerator -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S T Z U V : Plane K} {f g p q M : K[X]} {J u z a b c v w : K}
    {i j d n m B k l : ℕ}
    {F G H' L U' V' A D b₀ b₁ b₂ b₃ : K[X]} {α : K} {r : ℕ}
open TwoTwentyEight

/-- F, G, H are the first three normalized numerators after the first
nonzero row. The denominator exponents are respectively 3, 5 and 7. -/
structure Rows (Z : Plane K) (α : K) (F G H : K[X]) : Prop where
  nz : α ≠ 0
  low : ∀ i < 4, span K^7 ∣ coeffX Z i
  base : Profile Z 4 6 (C α)
  first : Profile Z 5 4 (C α*F)
  second : Profile Z 6 2 (C α*G)
  third : Profile Z 7 0 (C α*H)

theorem Clearing.rows (t : Clearing P Q Z) (h : Twin P Q R f J) :
    ∃ α F G H, Rows Z α F G H := by
  obtain ⟨D,hd,he⟩ := t.profile h (i := 4) (l := 6) (by decide) (by decide) (by decide)
  rw [h.cancel] at he
  have hn : D ≠ 0 := by
    intro hh
    have e : EndPoint (0:K) (-1) := .inl ⟨rfl,rfl⟩
    exact (t.units h e).1 (by rw [Profile.value hd (by decide) e,hh,eval_zero,mul_zero])
  have hu : (span K^6*D).natDegree+1 ≤ 13 := hd.bound (by decide) (by
    intro j hj _
    rw [show j = 0 by omega,Nat.sub_zero]
    exact he)
  rw [natDegree_mul (span_monic.pow 6).ne_zero hn,natDegree_pow,span_degree] at hu
  have hh := eq_C_of_natDegree_eq_zero (show D.natDegree = 0 by omega)
  let α := D.coeff 0
  have ha : α ≠ 0 := fun hz => hn (hh.trans (by rw [show D.coeff 0 = 0 from hz,map_zero]))
  have he' (p : K[X]) : C α * (C α⁻¹*p) = p := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  obtain ⟨F,h₁,_⟩ := t.profile h (i := 5) (l := 4) (by decide) (by decide) (by decide)
  obtain ⟨G,h₂,_⟩ := t.profile h (i := 6) (l := 2) (by decide) (by decide) (by decide)
  obtain ⟨H,h₃,_⟩ := t.profile h (i := 7) (l := 0) (by decide) (by decide) (by decide)
  refine ⟨α,C α⁻¹*F,C α⁻¹*G,C α⁻¹*H,ha,?_,?_,by rwa [he'],by rwa [he'],by rwa [he']⟩
  · intro i hi
    exact ends_dvd (k := 14) (fun _ _ e => t.low h e) (by omega)
  · rw [hh] at hd
    exact hd

theorem Vanishes.read (v : Vanishes P Q U r) (t : Clearing P Q Z)
    (h : Twin P Q R f J) (hr : r ≤ 3) : rho 7 (coeffX (U*Z) (4+r)) = 0 := by
  obtain ⟨j,T,s,he⟩ := v
  have ha : Moment.Quiet P (den K*(U*Q)) 40 8 := by
    intro L T
    rw [mul_left_comm (den K),← mul_assoc L]
    exact h.quiet _ T
  have hb : x K^8 ∣ den K*(U*Q)-P*(U*Z) := by
    rw [mul_left_comm (den K),mul_left_comm P,← mul_sub]
    exact dvd_mul_of_dvd_right t.relation _
  obtain ⟨W,hw,hv⟩ := Moment.proper_exists (i := 4+r) (D := span K^7) (k := 13) s
    (by decide) den_monic ha hb (by omega)
  rw [rho_congr hw.rem,rho_low (by have := hw.degree; omega)]
  exact hv.trans he

omit [CharZero K] [IsAlgClosed K] in
theorem Profile.residue (a : Profile Z i l (C α*p)) (hl : l+n = 7) (q : K[X]) :
    rho 7 (q*coeffX Z i) = α*rho n (q*p) := by
  have hh : span K^7 ∣ q*coeffX Z i - span K^l*(C α*(q*p)) := by
    rw [mul_left_comm (C α),mul_left_comm (span K^l),← mul_sub]
    exact dvd_mul_of_dvd_right a.rem _
  rw [rho_congr hh,← hl,rho_shift,rho_C]

omit [CharZero K] [IsAlgClosed K] in
theorem Rows.early (w : Rows Z α F G H') (hi : i < 4) (q : K[X]) :
    rho 7 (q*coeffX Z i) = 0 :=
  rho_dvd (dvd_mul_of_dvd_right (w.low i hi) _)

omit [CharZero K] [IsAlgClosed K] in
theorem Rows.head (w : Rows Z α F G H') (q : K[X]) :
    rho 7 (q*coeffX Z 4) = α*rho 1 q := by
  have h₀ : Profile Z 4 6 (C α*1) := by rw [mul_one]; exact w.base
  simpa using Profile.residue h₀ (n := 1) rfl q

theorem Rows.read0 (w : Rows Z α F G H') (h : Twin P Q R f J) (t : Clearing P Q Z)
    (v : Vanishes P Q U 0) : rho 1 (coeffX U 0) = 0 := by
  have hh := v.read t h (by decide)
  norm_num only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add] at hh
  rw [w.head,
    w.early (i := 3) (by decide),w.early (i := 2) (by decide),w.early (i := 1) (by decide),
    w.early (i := 0) (by decide)] at hh
  simp only [add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left w.nz

theorem Rows.read1 (w : Rows Z α F G H') (h : Twin P Q R f J) (t : Clearing P Q Z)
    (v : Vanishes P Q U 1) : rho 3 (coeffX U 0*F)+rho 1 (coeffX U 1) = 0 := by
  have hh := v.read t h (by decide)
  norm_num only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add] at hh
  rw [Profile.residue w.first (n := 3) rfl,
    w.head,
    w.early (i := 3) (by decide),w.early (i := 2) (by decide),w.early (i := 1) (by decide),
    w.early (i := 0) (by decide)] at hh
  simp only [add_zero,← mul_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left w.nz

theorem Rows.read2 (w : Rows Z α F G H') (h : Twin P Q R f J) (t : Clearing P Q Z)
    (v : Vanishes P Q U 2) : rho 5 (coeffX U 0*G)+rho 3 (coeffX U 1*F)+rho 1 (coeffX U 2) = 0 := by
  have hh := v.read t h (by decide)
  norm_num only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add] at hh
  rw [Profile.residue w.second (n := 5) rfl,
    Profile.residue w.first (n := 3) rfl,
    w.head,
    w.early (i := 3) (by decide),w.early (i := 2) (by decide),w.early (i := 1) (by decide),
    w.early (i := 0) (by decide)] at hh
  simp only [add_zero,← mul_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left w.nz

theorem Rows.read3 (w : Rows Z α F G H') (h : Twin P Q R f J) (t : Clearing P Q Z)
    (v : Vanishes P Q U 3) : rho 7 (coeffX U 0*H')+rho 5 (coeffX U 1*G)+rho 3 (coeffX U 2*F)+rho 1 (coeffX U 3) = 0 := by
  have hh := v.read t h (by decide)
  norm_num only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add] at hh
  rw [Profile.residue w.third (n := 7) rfl,
    Profile.residue w.second (n := 5) rfl,
    Profile.residue w.first (n := 3) rfl,
    w.head,
    w.early (i := 3) (by decide),w.early (i := 2) (by decide),w.early (i := 1) (by decide),
    w.early (i := 0) (by decide)] at hh
  simp only [add_zero,← mul_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left w.nz

end J2.DoubleSeven
