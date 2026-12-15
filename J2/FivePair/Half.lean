module

public import J2.TwoEighty.Level
public import J2.Poles.ReindexFace
public import J2.Residue.TripleTests
public import J2.Crossing.Primitive

/-! # The two equal groups on the half slope after an eight-plus-four split -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

def Half (P : Plane K) (E : ℕ) (a : K) : Prop :=
  Bound (inward 1 2) P (-↑(2*E:ℕ)) ∧
  ∀ z : K, (initialCol P 1 2 (2*E)).rootMultiplicity z ≤ E ∧
    ((initialCol P 1 2 (2*E)).rootMultiplicity z = E → z^2 = a)

variable [CharZero K] [IsAlgClosed K]

theorem twins (h : OuterOrders P m E) (ht : Top (dir 2 1) P (4*E))
    (hd : (faceCol (dir 2 1) (4*E) P).natDegree = 2*E)
    (ho : (faceCol (dir 2 1) (4*E) P).rootMultiplicity 0 < 2*E) :
    ∃ a : K, ∀ z : K, (faceCol (dir 2 1) (4*E) P).rootMultiplicity z ≤ E ∧
      ((faceCol (dir 2 1) (4*E) P).rootMultiplicity z = E → z^2 = a) := by
  let f := faceCol (dir 2 1) (4*E) P
  have he := h.ep
  have hn : f ≠ 0 := ht.faceCol_ne (by decide)
  have hg : Gaps 2 f := nonintegral_gap (by decide : ¬ dir 2 1 0 ∣ dir 2 1 1)
  change f.natDegree = 2*E at hd
  change f.rootMultiplicity 0 < 2*E at ho
  obtain ⟨z,hz,hv,hs⟩ := hg.order_at_zero hn (by omega)
  have hu := Nat.le_of_dvd hv (h.orders (by decide) (by decide)
    (by rw [dir_zero]; omega) ht z)
  change E ≤ f.rootMultiplicity z at hu
  have hz' : f.rootMultiplicity z = E := by omega
  have h₀ : f.rootMultiplicity 0 = 0 := by omega
  obtain ⟨T,hT⟩ := face_orbits (by decide : 0 < 2) ht
  change Orbits f T 2 (f.rootMultiplicity 0) at hT
  have ht' : T.natDegree = E := by have := hT.total; omega
  rw [hT.order hz] at hz'
  refine ⟨z^2,fun t => ?_⟩
  by_cases ht : t = 0
  · subst t; change f.rootMultiplicity 0 ≤ E ∧ (f.rootMultiplicity 0 = E → _)
    rw [h₀]
    exact ⟨by omega,by intro; omega⟩
  change f.rootMultiplicity t ≤ E ∧ (f.rootMultiplicity t = E → _)
  rw [hT.order ht]
  refine ⟨(order_le_degree _ _).trans_eq ht',fun h' => ?_⟩
  by_contra hn'
  have := Cover.two_orders hT.ne hn'
  omega

theorem half (h : OuterOrders P m E) (hm : m = 3*E) (hp : Level (dir 1 1) P m)
    (hk : (faceCol (dir 1 1) m P).rootMultiplicity 0 = 2*E)
    (hu : ¬ Bound (axis 0) P E) :
    ∃ a : K, Half (invert 1 m P) E a := by
  obtain ⟨v,L,hy,hx,hl,ht,hd,ho⟩ := next_diagonal h.vertex hp hk (by omega) hu
  have he := h.ep
  have hL : v 0*E < L := by
    rw [hl]
    exact lt_add_of_pos_right _ (mul_pos hy (by positivity))
  have hf := ht.faceCol_ne (by omega)
  have hg := faceCol_gaps hy hx L P
  obtain ⟨a,_,ha,hu⟩ := hg.order_at_zero hf (by omega)
  have ha' := Nat.le_of_dvd ha (h.orders hy (by omega) hL ht a)
  have hv : v 0 = 2*v 1 := by
    by_contra hh
    have hg' : Gaps 3 (faceCol v L P) := by
      rcases lt_or_gt_of_ne hh with hv|hv
      · exact between (p := 1) hy (by simpa) (by simpa) le_rfl
      exact separated (p := 2) hy (by simpa)
    obtain ⟨t,_,ht',hv⟩ := hg'.order_at_zero hf (by omega)
    have := Nat.le_of_dvd ht' (h.orders hy (by omega) hL ht t)
    omega
  have hwt : ∀ p, wt v p = v 1*wt (dir 2 1) p := by
    intro p
    rw [wt_pair,hv,wt_dir]; ring
  have heq : L = v 1*(4*E) := by rw [hl,hv]; push_cast; ring
  have t := ht.rescale hy hwt heq
  rw [faceCol,rescale_face hy.ne' hwt heq] at hd ho
  obtain ⟨a,ha⟩ := twins h t hd ho
  rw [show invert 1 m P = reindex (dir 1 1) m 1 P by simp [invert]]
  have hi : Bound (inward 1 2) (reindex (dir 1 1) m 1 P) (-↑(2*E:ℕ)) := by
    intro d hd
    obtain ⟨p,hp',rfl⟩ := reindex_hit hd
    have := t.bound p hp'
    rw [wt_dir] at this
    rw [wt_inward,idx_left,idx_right,wt_dir]
    omega
  have h₁ : Bound (dir 1 1) P m := by simpa [Level] using hp
  have h₂ : Starts (reindex (dir 1 1) m 1 P) (2*E) := by
    have hx : border (reindex (dir 1 1) m 1 P) = faceCol (dir 1 1) m P := h₁.border_reindex 1
    rw [← hx,row_order_zero] at hk
    exact ⟨fun h₀ => by rw [h₀,natTrailingDegree_zero] at hk; omega,hk⟩
  have h₃ : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) (reindex (dir 1 1) m 1 P) (-((↑(1:ℕ):ℤ)*↑(2*E:ℕ))) := by
    simpa using hi
  have h₄ := (h₁.return_face (by decide) (by decide : (2:ℤ) ≠ 0) (h₂.top h₃)).2
  norm_num [hm] at h₄
  refine ⟨a,hi,?_⟩
  unfold initialCol
  rw [h₃.border_reindex]
  norm_num [hm]
  unfold faceCol col at h₄
  rw [← h₄,show 2*(3*(E:ℤ)) + -(2*E) = 4*E by ring]
  exact ha

end J2.FivePair
