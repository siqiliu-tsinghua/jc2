module

public import J2.Path.Registration

/-! # Using the final step for the reverse distribution and the horizontal row -/

@[expose] public section
noncomputable section
open scoped Classical
namespace J2
open Opposite Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K}
  {r s u v A b p k w d : ℕ} {a t : K} {L : Polynomial K}

theorem Inherited.marks (h : Inherited P r u v d) (hk : Keller P Q) (hr : 0 < r)
    (he : Opposite.Edge P Q H r s A b p k w a)
    (ho : Orbits (row H) L p ((row H).rootMultiplicity 0)) :
    (⟨p,k,w,(row H).rootMultiplicity 0,masses L⟩ : Label) ∈ Opposite.marks A b d 1 := by
  have ht := ho.total
  rw [he.degree] at ht
  have hl : 0 < L.natDegree := by
    have := he.gap
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero,add_zero] at ht
    omega
  have hm := h.compatible he ho
  simp only [Label.compatible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hm
  refine List.mem_filter.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨he.occupied hk hr ho,he.reduced hk hr ho⟩⟩
  refine List.mem_filter.mpr ⟨mem_before he.pp he.slope he.primitive he.lower (he.upper hk hr)
    he.weight ?_ ?_ (by rw [one_mul]; exact hm.1) (by rw [one_mul]; exact List.dvd_sum hm.2)
    (fun i hi => ⟨masses_pos ho.ne hi,by rw [one_mul]; exact hm.2 i hi⟩) (masses_sorted _),
    Bool.and_eq_true_iff.mpr ⟨he.integer hk hr ho,he.count hk hr ho⟩⟩
  · rwa [masses_total]
  · rwa [masses_total]

theorem Inherited.centred (h : Inherited (translateX t P) r u v d) (hv : 0 < v)
    (hr : Horizontal P Q T r s A b) (ht : b < (row T).rootMultiplicity t) :
    masses (row T) ∈ centredRows A b ((row T).rootMultiplicity t) d := by
  obtain ⟨_,hs⟩ := hr.clock
  have hh := h.horizontal hv hr
  exact centred_mem ht ((masses_mem _).mpr ⟨t,(GD.root_mem hr.ne).mpr (hr.pos.trans ht),rfl⟩)
    (masses_sorted _) ((masses_total _).trans hr.degree) (horizontal_degree hs hr.degree hr.gt).1
    (fun i hi => ⟨masses_pos hr.ne hi,hh.2 i hi⟩) hr.rowTest

theorem list_has {α : Type*} {l : List α} {x : α} (h : x ∈ l) : (!l.isEmpty) = true := by
  cases l with
  | nil => contradiction
  | cons => rfl

theorem Sieve.mem_tracks {lo hi : ℕ} {x : Candidate} {z : Route} {l : List ℕ} {m : Label}
    (hc : x ∈ cornerCases lo hi) (hb : b ∈ x.heights)
    (hr : z ∈ x.routes b) (hl : l ∈ centredRows (x.g-b) b z.endpoint z.step)
    (hm : m ∈ Opposite.marks (x.g-b) b z.step 1) :
    (⟨x,b,z,l⟩ : Track) ∈ tracks lo hi := by
  refine List.mem_flatMap.mpr ⟨x,hc,List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨z,hr,?_⟩⟩⟩
  dsimp only
  have h₁ := list_has hl
  have h₂ := list_has hm
  simp only [Bool.not_eq_true'] at h₁ h₂
  rw [h₁,h₂, Bool.false_or,ite_eq_right (by decide)]
  exact List.mem_map.mpr ⟨l,hl,rfl⟩

end J2
