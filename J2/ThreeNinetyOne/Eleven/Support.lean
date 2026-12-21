module

public import J2.ThreeNinetyOne.Eleven.Input
public import J2.TwoTen.Ten.Transform

/-! # The two possible integer slopes and the late charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Poles Residue TwoTen.Ten

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V : Plane K} {z β J δ a : K} {l n : ℕ} {w : Weight}

/-- A property of the two original rows that we want to keep during descent. -/
def Stable (F : Plane K → Plane K → Prop) (l : ℕ) : Prop :=
  ∀ {U V : Plane K} {n : ℕ}, F U V → 0 < n → n ≤ l → ∀ a : K,
    F (subst (x K) (shiftY n a) U) (subst (x K) (shiftY n a) V)

namespace Input
variable (h : Input P Q R β J)
include h

theorem guide : Guides P 24 Q 30 30 ∧ OuterOrders P 48 24 :=
  h.data.outer_orders (by decide) (by decide) (by decide) (z := 0)
    (by rw [order h.nz]; decide) (by rw [order h.nz]; decide)

theorem proper (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 48)
    (hn : ¬ ∃ a : K, PureRow w P 48 a) :
    w 1 = 2*w 0 ∧ ∃ a : K, (faceCol w (48*w 1) P).rootMultiplicity a = 24 := by
  obtain ⟨i,p,k,d,x,hi,ht,hd,hco,h₁,h₂,_,hr,hk,hm,hs,hdiv,he,_⟩ :=
    h.guide.2.reduced_pole (W := 2) (c := 5) rfl h.data.equation h.data.jn rfl
      (by decide) hx (by omega) (by omega) hp hn
  have hq : p < i := by
    exact_mod_cast lt_of_mul_lt_mul_left (by rw [← h₂,← h₁]; exact hy : d*↑p < d*↑i) hd.le
  have he' : p = 1 ∧ i = 2 ∧ k = 1 := by
    have : p ≤ 2 := by have := Nat.le_mul_of_pos_right p hk; omega
    have hf : ∀ i : Fin 10, ∀ p : Fin 3, 0 < p.val → p.val < i.val →
        i.val < 5*p.val → Nat.gcd i.val p.val = 1 →
        2*i.val-p.val ∣ 5*p.val-i.val → p.val = 1 ∧ i.val = 2 := by decide +kernel
    have hk' : k = 1 := by omega
    rw [hk',mul_one] at hdiv
    obtain ⟨h₃,h₄⟩ := hf ⟨i,by omega⟩ ⟨p,by omega⟩ ht hq hr hco hdiv
    exact ⟨h₃,h₄,hk'⟩
  obtain ⟨rfl,rfl,rfl⟩ := he'
  exact ⟨by rw [h₁,h₂]; simp [mul_comm],x,he⟩

theorem before (hx : 0 < w 0) (hy : 2*w 0 < w 1) (hp : Level w P 48) :
    ∃ a : K, PureRow w P 48 a := by
  by_contra hn
  have := (h.proper hx (by omega) hp hn).1
  omega

theorem partner (hl : 0 < l) (hu : l ≤ 2) (hp : Level (dir l 1) P 48) :
    Level (dir l 1) Q 60 := by
  have hn : Q ≠ 0 := fun he =>
    (h.data.monic.pow 5).ne_zero (by rw [← h.data.second,he,map_zero])
  exact h.guide.1.double (by decide) h.guide.2.vertex hn hl hu hp

theorem diagonal_with {F : Plane K → Plane K → Prop} (hf : F P Q) (hsf : Stable F l)
    (hl : 2 ≤ l) (hu : l ≤ 7) (hp : Level (dir 1 l) P 48) :
    ∃ U V W, Input U V W β J ∧ Level (dir 1 2) U 48 ∧ F U V := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨_,_,_,h,by simpa using hp,hf⟩
  | succ k hk ih =>
    obtain ⟨a,ha⟩ := h.before (by simp) (by simp; omega) hp
    obtain ⟨hb,hrow⟩ := ha.translate hp (by simp) (n := k+1) (by simp)
    have hs := h.shift (by omega) hu a
    refine ih hs (hsf hf (by omega) le_rfl a) (fun g i j => hsf g i (by omega))
      (by omega) (advance hb hrow (by decide) (by simp) rfl (by simp) ?_)
    intro u t hu' ht he
    apply hs.before _ _ he
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have hk' : (2:ℤ) ≤ k := by omega
    nlinarith

theorem diagonal (hl : 2 ≤ l) (hu : l ≤ 7) (hp : Level (dir 1 l) P 48) :
    ∃ U V W, Input U V W β J ∧ Level (dir 1 2) U 48 := by
  obtain ⟨U,V,W,g,b,_⟩ := h.diagonal_with (F := fun _ _ => True) trivial
    (by intro _ _ _ _ _ _ _; trivial) hl hu hp
  exact ⟨U,V,W,g,b⟩

theorem sides (hp : Level (dir 1 1) P 48)
    (ho : (faceCol (dir 1 1) (↑(48:ℕ)) P).rootMultiplicity 0 = 24) :
    Bound (axis 0) P 24 ∧ Bound (axis 0) Q 30 := by
  obtain ⟨hg,g⟩ := h.guide
  have hb := g.cap_one rfl hp ho
  exact ⟨hb,hg.right (by decide) (by decide) g.vertex (by decide) hb h.data.table.monic.bound⟩

theorem inner : Bound (inward 1 2) P (-44) ∧ Bound (inward 1 2) Q (-55) := by
  have ht := h.terminal
  exact ⟨ht.first,ht.second⟩

theorem support_with {F : Plane K → Plane K → Prop} (hf : F P Q) (hsf : Stable F 1)
    (hp : Level (dir 1 1) P 48) :
    ∃ U V W δ, Input U V W β J ∧ Box U 24 4 δ ∧ Box V 30 5 δ ∧ F U V := by
  obtain ⟨a,ha|ha⟩ := h.guide.2.choose_root rfl hp
  · have hv := h.guide.2.vertex
    have ht := top_of_mem hp hv (by simp [wt_idx])
    have ht' : PureRow (dir 1 1) P 48 a := full_multiplicity (ht.faceCol_ne (by decide))
      (hp.faceCol_degree hv (by decide) (by decide)) (by simpa using ha)
    obtain ⟨hb,hm⟩ := ht'.translate hp (n := 1) (by decide) (by decide)
    have f := h.shift (n := 1) (by decide) (by decide) a
    have h₁ := f.guide.2.half rfl hb hm
    have h₂ := f.partner (l := 2) (by decide) le_rfl h₁
    exact ⟨_,_,_,0,f,half_box h₁ f.inner.1,half_box h₂ f.inner.2,hsf hf (by decide) le_rfl a⟩
  have f := h.shift (n := 1) (by decide) (by decide) a
  have hb : Level (dir 1 1) (move a P) 48 := moved hp a
  have hd : (faceCol (dir 1 1) (↑(48:ℕ)) (move a P)).rootMultiplicity 0 = 24 := by
    rw [move,OuterOrders.diagonal_shift hp a (by rw [zero_add,ha]; omega),zero_add,ha]
  obtain ⟨δ,hδ,hδ'⟩ := f.guide.2.other_root rfl hb hd
  change (faceCol (dir 1 1) (↑(48:ℕ)) (move a P)).rootMultiplicity δ = 24 at hδ'
  have l := f.shift (n := 1) (by decide) (by decide) δ
  have hi : Level (dir 1 1) (move δ (move a P)) 48 := moved hb δ
  have hi' : (faceCol (dir 1 1) (↑(48:ℕ)) (move δ (move a P))).rootMultiplicity 0 = 24 := by
    rw [move,OuterOrders.diagonal_shift hb δ (by rw [zero_add,hδ']; omega),zero_add,hδ']
  obtain ⟨h₁,h₂⟩ := f.sides hb hd
  obtain ⟨h₃,h₄⟩ := l.sides hi hi'
  exact ⟨_,_,_,δ,f,⟨hb,h₁,h₃,fun he => (hδ he).elim,f.inner.1⟩,
    ⟨f.partner (l := 1) (by decide) (by decide) hb,h₂,h₄,fun he => (hδ he).elim,f.inner.2⟩,hsf hf (by decide) le_rfl a⟩

theorem support (hp : Level (dir 1 1) P 48) :
    ∃ U V W δ, Input U V W β J ∧ Box U 24 4 δ ∧ Box V 30 5 δ := by
  obtain ⟨U,V,W,δ,g,b,c,_⟩ := h.support_with (F := fun _ _ => True) trivial
    (by intro _ _ _ _ _ _ _; trivial) hp
  exact ⟨U,V,W,δ,g,b,c⟩

/-- The two late possibilities share a pair of boxes. In the early case
we keep one order on the first non-pure row. -/
theorem split_from {F : Plane K → Plane K → Prop} (hf : F P Q) (hsf : Stable F l)
    (hl : 2 ≤ l) (hu : l ≤ 7) (hp : Level (dir 1 l) P 48) :
    ∃ U V W, Input U V W β J ∧
      ((∃ δ, F U V ∧ Box U 24 4 δ ∧ Box V 30 5 δ) ∨
       (Level (dir 1 2) U 48 ∧ ∃ a : K, (faceCol (dir 1 2) 96 U).rootMultiplicity a = 24)) := by
  obtain ⟨U,V,W,g,hp,hg⟩ := h.diagonal_with hf hsf hl hu hp
  by_cases hn : ∃ a : K, PureRow (dir 1 2) U 48 a
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hb,hf⟩ := ha.translate hp (n := 2) (by decide) (by decide)
    have hs := g.shift (n := 2) (by decide) (by decide) a
    have hd : Level (dir 1 1) (subst (x K) (shiftY 2 a) U) 48 := by
      refine advance hb hf (by decide) (by decide) rfl (by decide) ?_
      intro i j hi hj hl
      by_contra hne
      have hh := (hs.proper (w := blend (dir 1 2) (dir 1 1) i j)
        (by simp [blend]; omega) (by simp [blend]; omega) hl hne).1
      simp [blend] at hh
      omega
    obtain ⟨U',V',W',δ,h',hp',hq',hk⟩ := hs.support_with (hsf hg (by decide) hl a)
      (fun f i j => hsf f i (by omega)) hd
    exact ⟨_,_,_,h',.inl ⟨δ,hk,hp',hq'⟩⟩
  exact ⟨_,_,_,g,.inr ⟨hp,(g.proper (by decide) (by decide) hp hn).2⟩⟩

theorem split :
    ∃ U V W, Input U V W β J ∧
      ((∃ δ, Box U 24 4 δ ∧ Box V 30 5 δ) ∨
       (Level (dir 1 2) U 48 ∧ ∃ a : K, (faceCol (dir 1 2) 96 U).rootMultiplicity a = 24)) := by
  obtain ⟨U,V,W,g,⟨δ,_,hp,hq⟩|h⟩ := h.split_from (F := fun _ _ => True) trivial
    (by intro _ _ _ _ _ _ _; trivial) (by decide) le_rfl h.data.table.first
  · exact ⟨U,V,W,g,.inl ⟨δ,hp,hq⟩⟩
  exact ⟨U,V,W,g,.inr h⟩

end Input

end J2.ThreeNinetyOne.Eleven
