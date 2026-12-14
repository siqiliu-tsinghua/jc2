module

public import J2.Pivot.Disc

/-! # Lifting the complete root multiset without a monicity assumption -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L]
namespace Point
variable {h : Point K L} {P Q : Polynomial h.O} {F G : Polynomial L} {f g : Polynomial K}
    {s t : Multiset L} {a b : K} {u v : L}

theorem reads_linear (h : Point K L) (z : L) :
    ∃ (P : Polynomial h.O) (c : L), c ≠ 0 ∧ P.map h.O.subtype = C c*(X-C z) ∧
      h.Reads {z} P := by
  by_cases hz : z ∈ h.O
  · let w : h.O := ⟨z,hz⟩
    refine ⟨X-C w,1,one_ne_zero,?_,h.reads_inside w⟩
    rw [Polynomial.map_sub,map_X,map_C,map_one,one_mul]
    rfl
  exact h.reads_outside z hz

theorem reads_product (h : Point K L) (s : Multiset L) :
    ∃ (P : Polynomial h.O) (c : L), c ≠ 0 ∧
      P.map h.O.subtype = C c*(s.map fun z => X-C z).prod ∧ h.Reads s P := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1,1,one_ne_zero,by simp,h.reads_one⟩
  | @cons z s ih =>
    obtain ⟨P,c,hc,hP,hp⟩ := h.reads_linear z
    obtain ⟨Q,d,hd,hQ,hq⟩ := ih
    refine ⟨P*Q,c*d,mul_ne_zero hc hd,?_,?_⟩
    · rw [Polynomial.map_mul,hP,hQ,map_mul,Multiset.map_cons,Multiset.prod_cons]
      ring
    rw [← Multiset.singleton_add]
    exact hp.mul hq

theorem primitive_ratio (hp : P.map h.ρ ≠ 0)
    (he : Q.map h.O.subtype = C u*P.map h.O.subtype) : u ∈ h.O := by
  obtain ⟨i,hi⟩ : ∃ i, (P.map h.ρ).coeff i ≠ 0 := by
    by_contra! hn
    exact hp (Polynomial.ext fun i => (hn i).trans (coeff_zero i).symm)
  rw [coeff_map] at hi
  have hv : h.ν (h.O.subtype (P.coeff i)) = 1 := h.val _ hi
  have hu := (h.O.valuation_le_one_iff _).mpr (Q.coeff i).prop
  change h.ν (h.O.subtype (Q.coeff i)) ≤ 1 at hu
  rw [← coeff_map,he,coeff_C_mul,coeff_map,map_mul,hv,mul_one] at hu
  exact (h.O.valuation_le_one_iff _).mp hu

theorem Reads.change (hp : h.Reads s P) (hq : Q.map h.ρ ≠ 0)
    (he : Q.map h.O.subtype = C u*P.map h.O.subtype) : h.Reads s Q := by
  let z : h.O := ⟨u,primitive_ratio hp.nz he⟩
  have hh : Q = C z*P := by
    apply map_injective h.O.subtype h.O.subtype_injective
    rw [Polynomial.map_mul,map_C]
    exact he
  rw [hh,Polynomial.map_mul,map_C] at hq
  have hz : h.ρ z ≠ 0 := fun he => hq (by rw [he,map_zero,zero_mul])
  have hm : h.Reads 0 (C z) := by
    refine ⟨by rw [map_C];exact C_ne_zero.mpr hz,fun a => ?_,fun a v _ => ?_⟩
    · rw [map_C,rootMultiplicity_C];simp [block]
    rw [map_C,eval_C]
    exact h.val z hz
  rw [hh]
  simpa only [zero_add] using hm.mul hp

theorem reads [IsAlgClosed L] (hp : P.map h.ρ ≠ 0) :
    h.Reads (P.map h.O.subtype).roots P := by
  let F := P.map h.O.subtype
  obtain ⟨Q,c,hc,hQ,hq⟩ := h.reads_product F.roots
  refine hq.change hp (u := F.leadingCoeff/c) ?_
  change F = _
  rw [hQ,← mul_assoc,← map_mul,div_mul_cancel₀ _ hc]
  exact (IsAlgClosed.splits F).eq_prod_roots

end Point

end J2.Pivot
