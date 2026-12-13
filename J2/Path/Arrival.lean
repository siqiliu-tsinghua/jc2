module

public import J2.Path.Step
public import J2.Path.Rows

/-! # Reading an inherited step at the horizontal and the opposite edge -/

@[expose] public section
noncomputable section
open MvPolynomial
open scoped Classical
namespace J2
open Opposite

def Opposite.Label.compatible (w : Label) (d : ℕ) :=
  decide (d ∣ w.e) && w.orders.all fun i => decide (d ∣ i)

namespace Inherited

variable {K : Type*} [Field K] {P Q H T : Plane K} {L : Polynomial K} {a t : K}
  {u v d r s A b p k w : ℕ}

theorem reverse (h : Inherited P r u v d) (he : Edge P Q H r s A b p k w a) (y : K) :
    d ∣ (row H).rootMultiplicity y := by
  have hw : Later u v (reverseDir p k) := by
    right
    rw [reverseDir,dir_zero,dir_one]
    have := he.pp
    have := he.slope
    omega
  apply h a hw he.first (μ := fun F => ((col F).rootMultiplicity y:ℤ)) (scales_col y)
  obtain ⟨α,_,ha,_,hf,_⟩ := he.powers
  rw [hf,map_mul,map_pow,col_C,col_flip,
    Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr ha) (pow_ne_zero _ he.ne)),
    Polynomial.rootMultiplicity_C,zero_add,order_pow he.ne]

variable [CharZero K] [IsAlgClosed K]

theorem compatible (h : Inherited P r u v d) (he : Edge P Q H r s A b p k w a)
    (ho : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (Label.mk p k w ((row H).rootMultiplicity 0) (masses L)).compatible d = true := by
  simp only [Label.compatible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨h.reverse he 0,fun i hi => ?_⟩
  obtain ⟨z,hz,rfl⟩ := (masses_mem L).mp hi
  have hn : z ≠ 0 := by
    intro h₀
    subst z
    exact ho.nz ((Polynomial.mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hz))
  obtain ⟨y,_,hy⟩ := ho.realize z hn
  rw [← hy]
  exact h.reverse he y

omit [IsAlgClosed K] in
theorem horizontal (h : Inherited (translateX t P) r u v d) (hv : 0 < v)
    (hr : Horizontal P Q T r s A b) :
    d ∣ b ∧ ∀ i ∈ masses (row T), d ∣ i := by
  have hn := hr.translate t
  obtain ⟨α,ha,he⟩ := hr.translate_power t
  have hw : Later u v (axis 1) := .inl ⟨by decide,⟨by simp [axis,hv]⟩⟩
  have ht := hn.minimal.horizontal hn.left
  have hf := translateX_hom t hr.homogeneous
  have hh := (map_ne_zero_iff _ (translateX_auto t).1).mpr hr.nz
  refine ⟨h.order hw ht he ha hh (scales_max (axis 1)) (top_of_homogeneous hf hh).weightMax,?_⟩
  intro i hi
  obtain ⟨y,_,rfl⟩ := (masses_mem _).mp hi
  apply h.order hw ht he ha hh (μ := fun F => ((row F).rootMultiplicity (y-t):ℤ))
    (scales_root (y-t))
  rw [row_translate,order_comp hr.ne (by simp),Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_C,sub_add_cancel]

theorem rows (h : Inherited (translateX t P) r u v d) (hv : 0 < v)
    (hr : Horizontal P Q T r s A b) :
    masses (row T) ∈ Sieve.rows A b d 1 := by
  obtain ⟨_,hs⟩ := hr.clock
  refine List.mem_filter.mpr ⟨mem_partitions (masses_sorted _) ((masses_total _).trans hr.degree)
    (fun i hi => ⟨masses_pos hr.ne hi,by rw [one_mul]; exact (h.horizontal hv hr).2 i hi⟩)
    (fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) i hi |>.trans_eq
      ((masses_total _).trans hr.degree)) (horizontal_degree hs hr.degree hr.gt).1,hr.rowTest⟩

end Inherited
end J2
