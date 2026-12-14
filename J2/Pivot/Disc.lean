module

public import J2.Pivot.Place

/-! # Counting roots and evaluating products in an open residue disc -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L] {h : Point K L} {a b : K} {u v : L} {F G : Polynomial L} {f g : Polynomial K}

namespace Point

def Close (h : Point K L) (a : K) (u : L) : Prop := h.ν (u-h.ι a) < 1

theorem close_iff (h : Point K L) (a : K) (z : h.O) :
    h.Close a z ↔ h.ρ z = h.κ a := by
  have hh := h.O.valuation_lt_one_iff (z-h.incl a)
  rw [← IsLocalRing.residue_eq_zero_iff,map_sub,sub_eq_zero] at hh
  exact hh.symm

theorem Close.le (hu : h.Close a u) : h.ν u ≤ 1 := by
  have hv := (h.O.valuation_le_one_iff (h.ι a)).mpr (h.incl a).prop
  rw [← sub_add_cancel u (h.ι a)]
  exact (h.ν.map_add ..).trans (max_le (le_of_lt hu) hv)

theorem Close.integral (hu : h.Close a u) : u ∈ h.O :=
  (h.O.valuation_le_one_iff _).mp hu.le

theorem Close.unique (hu : h.Close a u) (hv : h.Close b u) : a = b := by
  let z : h.O := ⟨u,hu.integral⟩
  exact h.κ.injective (((h.close_iff a z).mp hu).symm.trans ((h.close_iff b z).mp hv))

theorem Close.diff (hu : h.Close a u) (hv : h.Close a v) : h.ν (u-v) < 1 := by
  rw [← sub_sub_sub_cancel_right u v (h.ι a)]
  exact (h.ν.map_sub ..).trans_lt (max_lt hu hv)

open scoped Classical
def block (h : Point K L) (a : K) (s : Multiset L) : Multiset L := s.filter (h.Close a)

theorem mem_block {s : Multiset L} : v ∈ h.block a s ↔ v ∈ s ∧ h.Close a v :=
  Multiset.mem_filter

theorem block_add (h : Point K L) (a : K) (s t : Multiset L) :
    h.block a (s+t) = h.block a s + h.block a t := Multiset.filter_add ..

structure Reads (h : Point K L) (s : Multiset L) (P : Polynomial h.O) : Prop where
  nz : P.map h.ρ ≠ 0
  count : ∀ a, (h.block a s).card = (P.map h.ρ).rootMultiplicity (h.κ a)
  value : ∀ a u, h.Close a u → h.ν ((P.map h.O.subtype).eval u) =
    ((h.block a s).map fun z => h.ν (u-z)).prod

variable {s t : Multiset L} {P Q : Polynomial h.O}

theorem Reads.mul (hp : h.Reads s P) (hq : h.Reads t Q) : h.Reads (s+t) (P*Q) := by
  have hn := mul_ne_zero hp.nz hq.nz
  refine ⟨by rw [Polynomial.map_mul]; exact hn,fun a => ?_,fun a u hu => ?_⟩
  · rw [block_add,Multiset.card_add,hp.count,hq.count,Polynomial.map_mul,rootMultiplicity_mul hn]
  rw [Polynomial.map_mul,eval_mul,map_mul,hp.value _ _ hu,hq.value _ _ hu,
    block_add,Multiset.map_add,Multiset.prod_add]

theorem one_order {E : Type*} [Field E] (a : E) : (1 : Polynomial E).rootMultiplicity a = 0 :=
  rootMultiplicity_eq_zero (by simp [IsRoot])

theorem reads_one (h : Point K L) : h.Reads 0 1 := by
  refine ⟨by simp,fun a => ?_,fun a u _ => ?_⟩ <;> simp [block,one_order]

theorem reads_inside (h : Point K L) (z : h.O) :
    h.Reads {(z:L)} (X-C z) := by
  refine ⟨by rw [Polynomial.map_sub,map_X,map_C]; exact X_sub_C_ne_zero _,
    fun a => ?_,fun a u hu => ?_⟩
  · simp only [Polynomial.map_sub,map_C,map_X,rootMultiplicity_X_sub_C,
      block,Multiset.filter_singleton,close_iff]
    split <;> simp_all [eq_comm]
  rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,block,Multiset.filter_singleton]
  split
  · simp
  next hv =>
    have ht : h.ρ z ≠ h.κ a := mt (h.close_iff a z).mpr hv
    let w : h.O := ⟨u,hu.integral⟩
    have he : h.ρ (w-z) ≠ 0 := by
      rw [map_sub,(h.close_iff a w).mp hu]
      exact sub_ne_zero.mpr ht.symm
    simpa using h.val (w-z) he

theorem reads_outside (h : Point K L) (z : L) (hz : z ∉ h.O) :
    ∃ (P : Polynomial h.O) (c : L), c ≠ 0 ∧ P.map h.O.subtype = C c*(X-C z) ∧
      h.Reads {z} P := by
  have hn : z ≠ 0 := fun he => hz (he ▸ h.O.zero_mem)
  let w : h.O := ⟨z⁻¹,(h.O.mem_or_inv_mem z).resolve_left hz⟩
  have hw : h.ρ w = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((h.O.valuation_lt_one_iff _).mpr (h.O.mem_nonunits_iff.mp
      (h.O.inv_mem_nonunits_iff.mpr (.inr hz))))
  have he : (1-C w*X).map h.ρ = 1 := by simp [hw]
  refine ⟨1-C w*X,-z⁻¹,neg_ne_zero.mpr (inv_ne_zero hn),?_,by rw [he];exact one_ne_zero,
    fun a => ?_,fun a u hu => ?_⟩
  · rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_one,map_X,map_C,map_neg]
    change 1-C z⁻¹*X = -C z⁻¹*(X-C z)
    rw [neg_mul, mul_sub,mul_comm (C z⁻¹) (C z),← map_mul,mul_inv_cancel₀ hn,map_one]
    ring
  · rw [he,one_order,block,Multiset.filter_singleton,ite_eq_right (fun ha => hz ha.integral)]
    rfl
  rw [block,Multiset.filter_singleton,ite_eq_right (fun ha => hz ha.integral)]
  let v : h.O := ⟨u,hu.integral⟩
  have hm : h.ρ ((1-C w*X).eval v) ≠ 0 := by
    rw [← eval_map_apply,he,eval_one]
    exact one_ne_zero
  rw [show u = h.O.subtype v from rfl,eval_map_apply]
  exact h.val _ hm

end Point

end J2.Pivot
