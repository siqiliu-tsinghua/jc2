module

public import J2.Poles.DoubleHeight
public import J2.Poles.ResidueCap

/-! # Coordinating the two exterior bounds at double height -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {E F p m : ℕ}

theorem Guides.double (h : Guides P E Q F F)
    (he : 0 < E) (hv : idx 0 (2*E) ∈ P.support) (hq : Q ≠ 0)
    (hp : 0 < p) (hu : p ≤ 2) (hb : Level (dir p 1) P (2*E)) :
    Level (dir p 1) Q (2*F) := by
  let n : ℤ := 2*F+1
  let w := dir (n*p) (n+1)
  have hx : w 0 = n*p := rfl
  have hy : w 1 = n+1 := rfl
  have hn : 0 < n := by unfold n; omega
  have ht : Level w P (2*E) := by
    intro d hd
    have hh := hb d hd
    rw [wt_dir,dir_one,mul_one,mul_one] at hh
    have hle : (d 1:ℤ) ≤ ↑(2*E:ℕ) := by
      have := mul_nonneg (Int.natCast_nonneg (d 0)) (Int.natCast_nonneg p)
      omega
    rw [wt_pair,hx,hy]
    linear_combination n*hh + hle
  have h₁ : w 0*E < ↑(2*E:ℕ)*w 1 := by
    rw [hx,hy,Nat.cast_mul,Nat.cast_ofNat]
    have hle := mul_le_mul_of_nonneg_left (show (p:ℤ) ≤ 2 by omega) hn.le
    linear_combination (E:ℤ)*hle + 2*(Int.natCast_pos.mpr he)
  obtain ⟨a,ha⟩ := top_exists w hq
  have hh := h (by omega) h₁ (top_of_mem ht hv (by simp [wt_idx])) ha
  have heq : a = ↑(2*F:ℕ)*w 1 := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr he.ne')
    push_cast at hh ⊢
    linear_combination hh
  intro d hd
  have h₂ := ha.bound _ hd
  rw [wt_pair,heq,hx,hy] at h₂
  rw [wt_dir,dir_one,mul_one,mul_one]
  by_contra! hgt
  have h₃ : (↑(2*F:ℕ):ℤ)+1 = n := by simp [n]
  apply lt_irrefl (0:ℤ)
  have h₄ : (0:ℤ) < 1 := by decide
  linear_combination h₂ + n*Int.add_one_le_of_lt hgt + Int.natCast_nonneg (d 1) +
    h₃ + h₄

namespace Poles.OuterOrders
open Polynomial

theorem diagonal_shift {z : K} (hp : Level (dir 1 1) P m) (a : K)
    (ho : (faceCol (dir 1 1) m P).rootMultiplicity (z+a) ≠ 0) :
    (faceCol (dir 1 1) m (subst (x K) (shiftY 1 a) P)).rootMultiplicity z =
      (faceCol (dir 1 1) m P).rootMultiplicity (z+a) := by
  have hn : faceCol (dir 1 1) m P ≠ 0 := by
    intro he
    exact ho (by rw [he,rootMultiplicity_zero])
  have hb : Bound (dir 1 1) P m := by simpa [Level] using hp
  have hh := hb.subst (bound_x K _) (bound_shiftY (n := 1) (by decide) a)
  rw [faceCol,← hh.border_reindex,reindex_shear (by decide),border_center,hb.border_reindex]
  change ((faceCol (dir 1 1) m P).comp (X+C a)).rootMultiplicity z = _
  rw [order_comp hn (by simp),eval_add,eval_X,eval_C]

variable [CharZero K] [IsAlgClosed K] (h : OuterOrders P m E) (hm : m = 2*E)
include h hm

omit [CharZero K] in
theorem choose_root (hp : Level (dir 1 1) P m) :
    ∃ a : K, (faceCol (dir 1 1) m P).rootMultiplicity a = m ∨
      (faceCol (dir 1 1) m P).rootMultiplicity a = E := by
  let f := faceCol (dir 1 1) m P
  have he := h.ep
  have ht : Top (dir 1 1) P m := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hd : f.natDegree = m := by simpa [f] using hp.faceCol_degree h.vertex (by decide) (by decide)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hn,hd]
    exact_mod_cast (by omega : m ≠ 0))
  have hh := (rootMultiplicity_pos hn).mpr ha
  have hl := (order_le_degree f a).trans_eq hd
  by_cases h' : f.rootMultiplicity a = m
  · exact ⟨a,.inl h'⟩
  have hv : E ∣ f.rootMultiplicity a := h.orders (by decide) (by decide)
    (by rw [dir_zero,one_mul]; omega) ht a
  have := Nat.le_of_dvd hh hv
  have := Nat.le_of_dvd (show 0 < m-f.rootMultiplicity a by omega)
    (Nat.dvd_sub (hm ▸ dvd_mul_left E 2) hv)
  exact ⟨a,.inr (show f.rootMultiplicity a = E by omega)⟩

theorem other_root (hp : Level (dir 1 1) P m)
    (ho : (faceCol (dir 1 1) m P).rootMultiplicity 0 = E) :
    ∃ a : K, a ≠ 0 ∧ (faceCol (dir 1 1) m P).rootMultiplicity a = E := by
  let f := faceCol (dir 1 1) m P
  have he := h.ep
  have ht : Top (dir 1 1) P m := top_of_mem (by simpa [Level] using hp) h.vertex (by simp [wt_idx])
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hd : f.natDegree = m := by simpa [f] using hp.faceCol_degree h.vertex (by decide) (by decide)
  have hg : Gaps 1 f := fun _ _ _ _ _ => by omega
  change f.rootMultiplicity 0 = E at ho
  obtain ⟨a,ha,hl,hu⟩ := hg.order_at_zero hn (by omega)
  have hdv : E ∣ f.rootMultiplicity a := h.orders (by decide) (by decide)
    (by rw [dir_zero,one_mul]; omega) ht a
  have := Nat.le_of_dvd hl hdv
  exact ⟨a,ha,show f.rootMultiplicity a = E by omega⟩

theorem cap_one (hp : Level (dir 1 1) P m)
    (ho : (faceCol (dir 1 1) m P).rootMultiplicity 0 = E) : Bound (axis 0) P E :=
  h.cap_of_endpoint (k := 1) (by omega) le_rfl (by simpa using hp)
    (.inr (by simpa using ho))

end Poles.OuterOrders

end J2
