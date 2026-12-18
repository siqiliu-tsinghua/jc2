module

public import J2.Twenty345.Cost
public import J2.Minors.Diagonal
public import J2.Residue.FirstWidth
public import J2.MomentOrder.Group

/-! # Isolating every diagonal entry of the moving Hankel matrix -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial Minors Residue Poles Hankel
open scoped Classical

variable {K : Type*} [Field K] {s t : Finset K} {z v J : K}
    {P Q R : Plane K} {f g : K[X]} {α : K → K} {i k : ℕ} {r q : Slot s t}

structure Marks (P Q : Plane K) (f : K[X]) (s t : Finset K) (α : K → K) : Prop where
  sub : t ⊆ s
  triple : ∀ z ∈ t, f.rootMultiplicity z = 3 ∧ Window P Q z (α z) 6 12 3 2
  double : ∀ z ∈ s, z ∉ t → f.rootMultiplicity z = 2 ∧ Window P Q z (α z) 4 14 4 0
  light : ∀ z ∉ s, f.rootMultiplicity z ≤ 1

variable [CharZero K] [IsAlgClosed K]

theorem marks_of_face (h : Face 2 3 5 4 20 P Q f J) (hu : ∀ t, f.rootMultiplicity t ≤ 3) :
    ∃ α, Marks P Q f (group f 3 ∪ group f 2) (group f 3) α := by
  have hh (z : K) : ∃ u, (f.rootMultiplicity z = 3 → Window P Q z u 6 12 3 2) ∧
      (f.rootMultiplicity z = 2 → Window P Q z u 4 14 4 0) := by
    by_cases h₃ : f.rootMultiplicity z = 3
    · obtain ⟨u,hu⟩ := triple_window_face h h₃
      exact ⟨u,fun _ => hu,by intro; omega⟩
    by_cases h₂ : f.rootMultiplicity z = 2
    · obtain ⟨u,hu⟩ := double_window_face h h₂
      exact ⟨u,by intro; omega,fun _ => hu⟩
    exact ⟨0,by intro; omega,by intro; omega⟩
  choose α ha using hh
  refine ⟨α,Finset.subset_union_left,?_,?_,?_⟩
  · intro z hz
    have h₃ := (mem_group (by decide : 0 < 3)).mp hz
    exact ⟨h₃,(ha z).1 h₃⟩
  · intro z hz he
    have h₂ := (mem_group (by decide : 0 < 2)).mp ((Finset.mem_union.mp hz).resolve_left he)
    exact ⟨h₂,(ha z).2 h₂⟩
  intro z hz
  rw [Finset.mem_union,mem_group (by decide : 0 < 3),mem_group (by decide : 0 < 2)] at hz
  have := hu z
  omega

theorem Input.marks (h : Input P Q R f J) :
    ∃ α, Marks P Q f (group f 3 ∪ group f 2) (group f 3) α :=
  marks_of_face h.toFace h.upper

namespace Marks

section

variable (h : Face 2 3 5 4 20 P Q f J) (b : Marks P Q f s t α)
include h b

omit [CharZero K] [IsAlgClosed K] in
theorem order_face (hz : z ∈ s) : 0 < (border P).rootMultiplicity z ∧
    (border P).rootMultiplicity z < 40 := by
  rw [h.first,order_pow h.monic.ne_zero]
  by_cases ht : z ∈ t
  · rw [(b.triple _ ht).1]; decide
  rw [(b.double _ hz ht).1]; decide

theorem early_face (hi : 2*i ≤ step r+step q)
    (he : 2*i < step r+step q ∨ r ≠ q ∨ z ≠ centre r)
    (hk : 0 < k) (hm : (border P).rootMultiplicity z = k)
    (hw : Value (center z P) (center z (probes α s t r*probes α s t q*Q)) k 128 i v) :
    v = 0 := by
  rw [h.first,order_pow h.monic.ne_zero] at hm
  by_cases hz : z ∈ s
  · have hn := cost_pair b.sub hz hi he
    have hd := (probes_order α z r).mul (probes_order α z q)
    by_cases ht : z ∈ t
    · obtain ⟨ho,hg⟩ := b.triple _ ht
      rw [ho] at hm
      subst k
      simp only [cost,ite_eq_left ht] at hn
      exact (hg (depth_pair ..) hd hw).1 (by omega)
    obtain ⟨ho,hg⟩ := b.double _ hz ht
    rw [ho] at hm
    subst k
    simp only [cost,ite_eq_right ht] at hn
    exact (hg (depth_pair ..) hd hw).1 (by omega)
  have := b.light z hz
  have := step_le r
  have := step_le q
  rw [map_mul] at hw
  exact MomentOrder.light (h.source.centered z).single (l := 2) (by omega)
    (by decide) (by omega) hk (by omega) hw

omit [CharZero K] [IsAlgClosed K] in
theorem visible_face (r : Slot s t)
    (hw : Value (center (centre r) P) (center (centre r) (probes α s t r*probes α s t r*Q))
      ((border P).rootMultiplicity (centre r)) 128 (step r) v) : v ≠ 0 := by
  have hn := cost_at b.sub r
  have hd := (probes_order α (centre r) r).mul (probes_order α (centre r) r)
  have hl := depth_self r
  rw [h.first,order_pow h.monic.ne_zero] at hw
  by_cases ht : centre r ∈ t
  · obtain ⟨ho,hg⟩ := b.triple _ ht
    rw [ho] at hw
    simp only [cost,ite_eq_left ht] at hn hl
    exact (hg (depth_pair ..) hd hw).2 (by omega) hl
  obtain ⟨ho,hg⟩ := b.double _ (centre_mem b.sub r) ht
  rw [ho] at hw
  simp only [cost,ite_eq_right ht] at hn hl
  exact (hg (depth_pair ..) hd hw).2 (by omega) hl

theorem diagonal_face {B : Plane K} (hb : border B = border P) (r q : Slot s t) (g : K[X])
    (hr : Read P (probes α s t r*probes α s t q*Q) B 40 128 g) (i : ℕ)
    (hi : 2*i ≤ step r+step q) :
    g.coeff i ≠ 0 ↔ 2*i = step r+step q ∧ r = q := by
  obtain ⟨U,hu,rfl⟩ := hr
  rw [slice_coeff]
  obtain ⟨hk,hm⟩ := b.order_face h (centre_mem b.sub r)
  have hv := hu.select_local (z := centre r) (by rw [hb]) hk hm
    (by have := step_le r; have := step_le q; omega : i < 128)
    (fun _ _ _ he => b.early_face h hi (.inr (.inr he)))
  constructor
  · intro hn
    by_contra he
    exact hn (b.early_face h hi (by
      rcases hi.eq_or_lt with h₁|h₁
      · exact .inr (.inl (fun h₂ => he ⟨h₁,h₂⟩))
      exact .inl h₁) hk rfl hv)
  rintro ⟨hi,rfl⟩
  obtain rfl : i = step r := by omega
  exact b.visible_face h r hv

theorem sharp_face {B : Plane K} (hb : border B = border P) {M : ℕ → K[X]} {d : ℕ} (hd : s.card+t.card = d+1)
    (ht : Minors.Table P Q B 40 128 d M) :
    Sharp (principal M (d+1)).det (15*t.card+7*(s.card-t.card)) := by
  let e := Fintype.equivFinOfCardEq (α := Slot s t) (show Fintype.card (Slot s t) = d+1
    by simpa [Slot] using hd)
  exact ht.diagonal e (probes α s t) (fun r => hd ▸ probes_low α r)
    (probes_free α s t) step (sum_step b.sub) (b.diagonal_face h hb)

end

variable (h : Input P Q R f J) (b : Marks P Q f s t α)
include h b

omit [CharZero K] [IsAlgClosed K] in
theorem order (hz : z ∈ s) : 0 < (border P).rootMultiplicity z ∧
    (border P).rootMultiplicity z < 40 :=
  b.order_face h.toFace hz

theorem early (hi : 2*i ≤ step r+step q)
    (he : 2*i < step r+step q ∨ r ≠ q ∨ z ≠ centre r)
    (hk : 0 < k) (hm : (border P).rootMultiplicity z = k)
    (hw : Value (center z P) (center z (probes α s t r*probes α s t q*Q)) k 128 i v) :
    v = 0 :=
  b.early_face h.toFace hi he hk hm hw

omit [CharZero K] [IsAlgClosed K] in
theorem visible (r : Slot s t)
    (hw : Value (center (centre r) P) (center (centre r) (probes α s t r*probes α s t r*Q))
      ((border P).rootMultiplicity (centre r)) 128 (step r) v) : v ≠ 0 :=
  b.visible_face h.toFace r hw

theorem diagonal (r q : Slot s t) (g : K[X])
    (hr : Read P (probes α s t r*probes α s t q*Q) P 40 128 g) (i : ℕ)
    (hi : 2*i ≤ step r+step q) :
    g.coeff i ≠ 0 ↔ 2*i = step r+step q ∧ r = q :=
  b.diagonal_face h.toFace rfl r q g hr i hi

theorem sharp {M : ℕ → K[X]} {d : ℕ} (hd : s.card+t.card = d+1)
    (ht : Minors.Table P Q P 40 128 d M) :
    Sharp (principal M (d+1)).det (15*t.card+7*(s.card-t.card)) :=
  b.sharp_face h.toFace rfl hd ht

end Marks
end J2.Twenty345
