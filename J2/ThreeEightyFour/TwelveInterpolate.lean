module

public import J2.ThreeEightyFour.TwelveSimple
import J2.Poles.Interpolate

/-! # A quadratic interpolant for the three simple directed residues -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical
variable {s t : Finset K} {A R B D : K[X]} {e u : K → K}


def bridge (s t : Finset K) (e : K → K) :=
  interp t (fun w => (nodes s).eval w ^ 2 * e w) 0

omit [IsAlgClosed K] [CharZero K] in
theorem bridge_degree (s : Finset K) (e : K → K) (ht : t.card = 3) :
    (bridge s t e).natDegree ≤ 2 := by
  unfold bridge interp
  refine natDegree_sum_le_of_forall_le _ _ (fun z hz => ?_)
  apply (natDegree_C_mul_le _ _).trans
  rw [nodes_degree,Finset.card_erase_of_mem hz,ht]

omit [IsAlgClosed K] [CharZero K] in
theorem nodes_zero (hz : z ∈ s) : (nodes s).eval z = 0 := by
  rw [nodes_split hz]
  simp

omit [IsAlgClosed K] [CharZero K] in
theorem nodes_dvd (h : ∀ z ∈ s, A.eval z = 0) : nodes s ∣ A := by
  unfold nodes
  exact Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hne => pairwise_coprime_X_sub_C (s := id) Function.injective_id hne)
    (fun z hz => dvd_iff_isRoot.mpr (h z hz))

omit [IsAlgClosed K] [CharZero K] in
theorem Mixed.nonzero (h : Mixed s t f R J e u) (ht : t.card = 3) : R ≠ 0 := by
  have hn : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz⟩ := hn
  have he : e z ≠ 0 := by
    intro he
    have := h.simple z hz
    exact h.nz (by simpa [he] using this.symm)
  have hl := h.weights (nodes (t.erase z))
    (by rw [nodes_degree,Finset.card_erase_of_mem hz,ht]; decide)
  rintro rfl
  rw [Finset.sum_eq_single_of_mem z hz] at hl
  · simp [he,nodes_eval (Finset.notMem_erase z t)] at hl
  · intro w hw hwz
    rw [nodes_zero (Finset.mem_erase.mpr ⟨hwz,hw⟩),zero_mul]

omit [IsAlgClosed K] [CharZero K] in
theorem Mixed.squares (h : Mixed s t (nodes s^3*nodes t) R J e u) :
    nodes t ∣ 6*bridge s t e^2*nodes s^5*derivative (nodes t)-C J := by
  apply nodes_dvd
  intro z hz
  have hh := h.simple z hz
  rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,nodes_zero hz,mul_zero,zero_add] at hh
  rw [eval_sub,eval_C,eval_mul,eval_mul,eval_mul,eval_pow,eval_pow,eval_ofNat,bridge,interp_eval hz]
  linear_combination hh

omit [IsAlgClosed K] [CharZero K] in
theorem Mixed.isolate (h : Mixed s t f R J e u) (hs : s.card = 3) (hz : z ∈ s)
    (hd : D.natDegree ≤ 1) :
    ∑ w ∈ t, (nodes (s.erase z)).eval w^2*D.eval w*e w =
      u z * (derivative (nodes (s.erase z)^2*D*R)).eval z := by
  have hl : (nodes (s.erase z)^2*D).natDegree ≤ 5 :=
    natDegree_mul_le.trans (by rw [natDegree_pow,nodes_degree,Finset.card_erase_of_mem hz,hs]; omega)
  have hh := h.weights _ hl
  simp only [eval_mul,eval_pow] at hh
  rw [hh,Finset.sum_eq_single_of_mem z hz]
  intro w hw hwz
  simp [derivative_mul,derivative_pow,nodes_zero (Finset.mem_erase.mpr ⟨hwz,hw⟩)]

omit [IsAlgClosed K] [CharZero K] in
theorem bridge_value (t : Finset K) (e : K → K) (hz : z ∈ s) :
    (bridge s t e).eval z =
    -(nodes t).eval z * ∑ w ∈ t, (nodes (s.erase z)).eval w^2*(w-z)*e w := by
  rw [bridge,interp,eval_finsetSum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w hw
  rw [nodes_split hz,nodes_split hw]
  simp
  ring

omit [IsAlgClosed K] [CharZero K] in
theorem bridge_slope (t : Finset K) (e : K → K) (hz : z ∈ s) :
    (derivative (bridge s t e)).eval z =
    -(derivative (nodes t)).eval z * (∑ w ∈ t, (nodes (s.erase z)).eval w^2*(w-z)*e w) -
      (nodes t).eval z * ∑ w ∈ t, (nodes (s.erase z)).eval w^2*e w := by
  rw [bridge,interp,map_sum,eval_finsetSum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro w hw
  rw [derivative_C_mul,nodes_split hz,nodes_split hw]
  simp [derivative_mul]
  ring

def minor (A L B R : K[X]) : K[X] :=
  derivative A*L*(derivative B*R-B*derivative R) - derivative (derivative A*L)*B*R

omit [IsAlgClosed K] [CharZero K] in
theorem Mixed.directions (h : Mixed s t f R J e u) (hs : s.card = 3) :
    nodes s ∣ minor (nodes s) (nodes t) (bridge s t e) R := by
  apply nodes_dvd
  intro z hz
  have hi := h.isolate hs hz (D := 1) (by simp)
  have hj := h.isolate hs hz (D := X-C z) (by simp)
  simp only [eval_one,mul_one] at hi
  simp only [eval_sub,eval_C,eval_X] at hj
  unfold minor
  simp only [eval_sub,eval_mul,bridge_value t e hz,bridge_slope t e hz,hi,hj]
  rw [nodes_split hz]
  simp [derivative_mul,derivative_pow]
  ring

structure Direction (A L B R : K[X]) (c : K) : Prop where
  bd : B.natDegree ≤ 2
  rd : R.natDegree ≤ 2
  rn : R ≠ 0
  cn : c ≠ 0
  square : L ∣ B^2*A^5*derivative L-C c
  minor : A ∣ Twelve.minor A L B R

omit [IsAlgClosed K] in
theorem Mixed.direction (h : Mixed s t (nodes s^3*nodes t) R J e u)
    (hs : s.card = 3) (ht : t.card = 3) :
    Direction (nodes s) (nodes t) (bridge s t e) R (J/6) := by
  refine ⟨bridge_degree s e ht,h.degree,h.nonzero ht,div_ne_zero h.nz (by norm_num),
    ?_,h.directions hs⟩
  obtain ⟨Z,hZ⟩ := h.squares
  refine ⟨Z*C ((6:K)⁻¹),?_⟩
  have hi : C ((6:K)⁻¹)*6 = 1 := by
    rw [← map_ofNat (C : K →+* K[X]) 6,← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  rw [div_eq_mul_inv,map_mul]
  linear_combination C ((6:K)⁻¹)*hZ -
    bridge s t e^2*nodes s^5*derivative (nodes t)*hi

theorem Column.direction (h : Column P Q f J) (ha : Attached P Q) :
    ∃ A L M B R : K[X], ∃ c v : K, Model 3 A L M c ∧ Direction A L B R v := by
  obtain ⟨hs,ht,_,⟨M,c,hm⟩,R,e,u,hr⟩ := h.six_sites ha
  exact ⟨_,_,M,_,R,c,_,hm,hr.direction hs ht⟩

end J2.ThreeEightyFour.Twelve
