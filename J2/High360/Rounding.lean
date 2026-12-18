module

public import J2.RationalMinors.Crossing
public import J2.Path.UniqueCenter

/-! # An order-four horizontal site makes the second pole inequality strict -/

@[expose] public section
noncomputable section
namespace J2.High360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}

theorem four (h : Branch P Q H z 120 2 3 84 24 4 1 12 3 k)
    (t : Horizontal P Q T 2 3 96 24) (hc : Centered P Q 2 3 96 24 84) :
    ∃ a : K, (slice P 48).rootMultiplicity a = 8 := by
  have hi : Inherited (translateX 0 P) 2 4 1 4 := by
    simpa only [translateX,map_zero,add_zero,subst_id,AlgHom.id_apply] using
      (show Inherited P 2 4 1 4 from h.inherit_step)
  have ht : Opposite.masses (row T) ∈ Sieve.centredRows 96 24 84 4 := by
    rw [← t.order_zero hc]
    exact hi.centred (by decide) t (by rw [t.order_zero hc]; decide)
  have hm : 4 ∈ Opposite.masses (row T) :=
    of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : (Sieve.centredRows 96 24 84 4).all (fun x => decide (4 ∈ x)) = true) _ ht)
  obtain ⟨a,_,ha⟩ := (Opposite.masses_mem _).mp hm
  exact ⟨a,(t.top_orders.2.2 a).trans (by rw [ha])⟩

omit [CharZero K] in
theorem strict_order (hf : f ≠ 0) (hg : g ≠ 0) (hp : p ≠ 0)
    (hi : g.natDegree+4*2*2 ≤ 2*f.natDegree) (hk : p.natDegree = 192)
    (hz : 2*f.rootMultiplicity 0 ≤ g.rootMultiplicity 0+14)
    (h₀ : p.rootMultiplicity 0 = 168) (h₁ : ∃ a : K, p.rootMultiplicity a = 8)
    (ho : ∀ z : K, z ≠ 0 → 2*f.rootMultiplicity z*48 ≤
      g.rootMultiplicity z*48+2*2*p.rootMultiplicity z) : False := by
  obtain ⟨a,ha⟩ := h₁
  have hn := mul_ne_zero (pow_ne_zero 96 hf) (X_sub_C_ne_zero a)
  have hr := mul_ne_zero (pow_ne_zero 48 hg) (pow_ne_zero 4 hp)
  have hd : f^96*(X-C a) ∣ g^48*p^4 := by
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hn
    apply Multiset.le_iff_count.mpr
    intro z
    rw [count_roots,count_roots,rootMultiplicity_mul hn,rootMultiplicity_mul hr,
      order_pow hf,order_pow hg,order_pow hp]
    by_cases he : z = a
    · subst z
      have he : a ≠ 0 := by rintro rfl; omega
      have := ho a he
      have hl := order_le_degree (X-C a) a
      rw [natDegree_X_sub_C] at hl
      omega
    have hy : (X-C a).rootMultiplicity z = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot,sub_ne_zero.mpr he])
    rw [hy,add_zero]
    by_cases hz' : z = 0
    · subst z; omega
    have := ho z hz'
    omega
  have hv := natDegree_le_of_dvd hd hr
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr),
    natDegree_pow,natDegree_pow,natDegree_pow,natDegree_X_sub_C,hk] at hv
  omega

end J2.High360
