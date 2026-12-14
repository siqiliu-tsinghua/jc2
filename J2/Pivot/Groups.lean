module

public import J2.Pivot.Chart

/-! # Two centers or a single orbit of equal critical clusters -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial Residue

variable {K L : Type*} [Field K] [Field L] {P Q : Plane K} {z J : K} {E D E' D' : ℤ} {a b m n k l i j : ℕ} {w : K} {u v t A B : ℕ}
variable [CharZero K] [IsAlgClosed K] [IsAlgClosed L]

namespace Point

/-- An upper bound on the order relative to the chosen infinitesimal.
Keeping this predicate opaque prevents expansion of very large powers of
the quotient value group during elaboration. -/
@[irreducible] def AtMost (h : Point K L) (n : ℕ) (x : h.O.ValueGroup) : Prop :=
  h.r^n ≤ x

variable (h : Point K L)

theorem transfer (hi : 0 < i) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) (center z P) (-(m:ℤ)))
    (hq : Bound (inward a b) (center z Q) (-(n:ℤ)))
    (ht : (border P).rootMultiplicity z = k) (hk : 1 < k)
    (hm : a*k = m) (hn : a+j = n)
    (hv : h.AtMost A (h.total i (move z a b m P) (move z a b n Q))) :
    h.AtMost (i*j*(k-1)+A) (h.single (i*b) P Q z) := by
  rw [AtMost] at hv ⊢
  rw [h.read hi ha hb hp hq ht hk hm hn,pow_add]
  exact mul_le_mul_right hv _


theorem terminal (hi : 0 < i) (ha : 0 < a) (hb : 0 < b)
    (hp : Bound (inward a b) (center z P) (-(m:ℤ)))
    (hq : Bound (inward a b) (center z Q) (-(n:ℤ)))
    (ht : (border P).rootMultiplicity z = k) (hk : 1 < k)
    (hm : a*k = m) (hn : a+j = n)
    (sep : h.Separation (h.line i (move z a b m P)) (h.line i (move z a b n Q)) 0) :
    h.AtMost (i*j*(k-1)) (h.single (i*b) P Q z) := by
  rw [AtMost]
  rw [h.read hi ha hb hp hq ht hk hm hn]
  have hh := h.all_lower hi (base_nz (move_degree hp ha hb ht (by omega) hm) hk) sep
  rw [zero_mul,pow_zero] at hh
  exact le_mul_of_one_le_right zero_le hh

theorem pair (hi : 0 < i) (hd : (border P).natDegree = t) (ht : 1 < t)
    (sep : h.Separation (h.line i P) (h.line i Q) m)
    (hne : z ≠ w) (hz : (border P).rootMultiplicity z = u)
    (hw : (border P).rootMultiplicity w = v) (hu : 1 < u) (hv : 1 < v)
    (h₁ : h.AtMost A (h.single i P Q z)) (h₂ : h.AtMost B (h.single i P Q w)) :
    h.AtMost ((A+B)+m*(t-1-((u-1)+(v-1)))) (h.total i P Q) := by
  rw [AtMost] at h₁ h₂ ⊢
  classical
  have hsz := base_order hz (by omega)
  have hsw := base_order hw (by omega)
  have he := h.estimate hi (base_nz hd ht) sep {z,w} (fun x => if x = z then A else B)
    (by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> omega)
    (by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · simpa using h₁
      simpa [hne.symm] using h₂)
  simpa [Finset.sum_insert (show z ∉ ({w} : Finset K) by simp [hne]),hne.symm,
    hsz,hsw,base_degree hd] using he

theorem uniform (hi : 0 < i) (hd : (border P).natDegree = t) (ht : 1 < t)
    (sep : h.Separation (h.line i P) (h.line i Q) m)
    (S : Finset K) (hs : S.card = l) (hu : 1 < u)
    (hz : ∀ z ∈ S, (border P).rootMultiplicity z = u)
    (h₁ : ∀ z ∈ S, h.AtMost A (h.single i P Q z)) :
    h.AtMost (l*A+m*(t-1-l*(u-1))) (h.total i P Q) := by
  unfold AtMost at h₁ ⊢
  have ho : ∀ z ∈ S, (base P).rootMultiplicity z = u-1 :=
    fun z ha => base_order (hz z ha) (by omega)
  have he := h.estimate hi (base_nz hd ht) sep S (fun _ => A)
    (by intro a ha; rw [ho _ ha]; omega) h₁
  rw [base_degree hd,Finset.sum_congr (s₁ := S) (f := fun z => (base P).rootMultiplicity z)
    (g := fun _ => u-1) rfl ho,Finset.sum_const,Finset.sum_const,hs,smul_eq_mul,smul_eq_mul] at he
  exact he

end Point

end J2.Pivot
