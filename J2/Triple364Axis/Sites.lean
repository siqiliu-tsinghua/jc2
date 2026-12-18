module

public import J2.Triple364Axis.ReadFour

/-! # Factoring the two orbits of fourfold roots -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open GD

def heavy (a b : K) : K[X] := (X^3-C a)*(X^3-C b)

structure Sites (f L : K[X]) (a b c : K) : Prop where
  an : a ≠ 0
  bn : b ≠ 0
  cn : c ≠ 0
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  pair : group L 4 = {a,b}
  shape : f = X*heavy a b^4*(X^3-C c)

omit [CharZero K] in
theorem Sites.swap (h : Sites f L a b c) : Sites f L b a c := by
  refine ⟨h.bn,h.an,h.cn,h.ab.symm,h.bc,h.ac,by rw [h.pair,Finset.pair_comm],?_⟩
  rw [h.shape,heavy,heavy,mul_comm (X^3-C a)]

variable [IsAlgClosed K]

theorem Setup.sites (h : Setup P Q f L J) : ∃ a b c, Sites f L a b c := by
  have ho := h.orbit
  have hm : L.Monic := by
    have hh := h.monic
    rw [Monic,ho.split,pow_one,leadingCoeff_mul,leadingCoeff_X,one_mul,leadingCoeff_expand ho.pp] at hh
    exact hh
  have hl := h.orders_four
  have hc : (group L 4).card =
      ((Opposite.masses L).map fun i => if i = 4 then 1 else 0).sum := by
    rw [Opposite.masses_sum,Finset.sum_boole,group,Nat.cast_id]
  rw [hl] at hc
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
  obtain ⟨c,hm',hc⟩ := (Opposite.masses_mem L).mp (show 1 ∈ Opposite.masses L by simp [hl])
  have h₀ (x : K) (hx : x ∈ L.roots.toFinset) : x ≠ 0 := by
    rintro rfl; exact ho.nz ((rootMultiplicity_pos ho.ne).mp ((root_mem ho.ne).mp hx))
  have hh (t : K) : L.rootMultiplicity t = 4 ↔ t ∈ [a,b] := by
    simp [← mem_group (by decide : 0 < 4),he]
  have ha := (hh a).mpr (by simp)
  have hb := (hh b).mpr (by simp)
  have hac : a ≠ c := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  obtain ⟨H,hH,hh',_⟩ := GD.Triples.split_uniform (xs := [a,b]) (n := 3) hm
    (by simp [hab]) (fun t ht => (hh t).mpr ht) (by
      intro t ht
      by_contra! hn
      have hp := (Opposite.masses_mem L).mpr ⟨t,(root_mem ho.ne).mpr (show
        0 < L.rootMultiplicity t by omega),rfl⟩
      simp [hl] at hp
      exact ht ((hh t).mp (by omega)))
  have hd : L.natDegree = 9 := by rw [← Opposite.masses_total,hl]; rfl
  rw [hh',((GD.Triples.monic _).pow _).natDegree_mul hH,natDegree_pow,GD.Triples.degree] at hd
  simp only [List.length_cons,List.length_nil] at hd
  have ht := hH.eq_X_add_C (show H.natDegree = 1 by omega)
  have ht' : H = X-C c := by
    have hr := (mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hm')
    rw [IsRoot,hh',ht] at hr
    simp [Triples.core,sub_ne_zero.mpr hac.symm,sub_ne_zero.mpr hbc.symm] at hr
    rw [ht,show H.coeff 0 = -c by linear_combination hr,map_neg,sub_eq_add_neg]
  refine ⟨a,b,c,h₀ _ ((root_mem ho.ne).mpr (by omega)),
    h₀ _ ((root_mem ho.ne).mpr (by omega)),h₀ _ hm',hab,hac,hbc,he,?_⟩
  rw [ho.split,hh',ht']
  simp [heavy,Triples.core,expand_X,expand_C,mul_assoc]

theorem Setup.rad_degree (h : Setup P Q f L J) : (rad f).natDegree = 10 := by
  let φ : ℕ → ℕ := fun n => if 0 < n then 1 else 0
  have hh := h.orbit.sum φ (by decide +kernel)
  rw [h.orbit.order_zero,← Opposite.masses_sum L,h.orders_four,Finset.sum_congr rfl (show
      ∀ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z) = 1 from
        fun z hz => ite_eq_left ((root_mem h.orbit.full_ne).mp hz))] at hh
  simpa [GD.rad_degree,φ] using hh

end J2.Triple364Axis
