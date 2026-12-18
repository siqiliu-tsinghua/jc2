module

public import J2.Small360.Observe

/-! # A simultaneous stopping rule for all branches below a given ratio -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] {P Q W U V : Plane K}
    {f g j p q l : K[X]} {a b c d E F A B D G L H T : ℤ} {u v z : K}
    {n r k m i : ℕ}

namespace Ray
variable (h : Ray P E c f)
include h

theorem update (w : h.Follows Q F D) (t : h.Tracks Q F B)
    (hr : ((r:ℤ)+1)*F ≤ T) (hu : u ≠ 0)
    (hv : localJac E T P V =
      x K^(T-((r:ℤ)+1)*F).toNat * (MvPolynomial.C u * (Q^r * localJac E F P Q))) :
    h.Follows V T ((r:ℤ)*B+D) := by
  unfold Follows
  rw [hv]
  have hy : ((r:ℤ)+1)*F-T ≤ 0 := by omega
  have hp : r*F+(E+F-c) ≤ E+T-c := by
    linear_combination hy
  have he : E+T-c-(r*F+(E+F-c)) = T-((r:ℤ)+1)*F := by ring
  have hh := (((t.power r).prod w).scale hu).pad hp
  rw [he] at hh
  exact hh

variable [CharZero K] [IsAlgClosed K]

def Final : Prop :=
  ∃ Q F B D, Nonempty (Stage P E c f Q F B D) ∧ E*h.d = h.A*(E+B-D) ∧
    ∀ t : Ray P E c f, t.d*h.A ≤ h.d*t.A → t.Follows Q F D

theorem halt (s : Stage P E c f Q F B D)
    (all : ∀ t : Ray P E c f, t.d*h.A ≤ h.d*t.A → t.Follows Q F D) : h.Final := by
  induction hs : (E+B-(D+c)).toNat using Nat.strong_induction_on generalizing Q F B D with
  | h n ih =>
    rcases (h.comparison s (all h le_rfl)).1.eq_or_lt with heq|hlt
    · exact ⟨Q,F,B,D,⟨s⟩,heq,all⟩
    have hp : c < E+B-D := lt_of_mul_lt_mul_left (h.high.trans hlt) h.pos.le
    have hrel : RowRel E (D+c-0-c) f s.j := by rw [show D+c-0-c=D by omega]; exact s.rel
    obtain ⟨V,T,B',L',g',j',k',l',hr',hdrop,r,d,ht,hL,he⟩ :=
      local_improve s.first s.other s.jac (by decide) h.ep h.fdeg hrel (by omega)
    have hd : d ≠ 0 := by
      intro hz
      exact l'.top.nonzero (by rw [he]; simp [hz])
    rw [show L' = ((r:ℤ)*B+D)+c by omega] at l' hr'
    rw [sub_zero,add_sub_cancel_right] at hr'
    refine ih (E+B'-((r*B+D)+c)).toNat (by omega)
      (Q := V) (F := T) (B := B') (D := r*B+D)
      ⟨g',j',s.first,k',l',hr'⟩ ?_ rfl
    intro t ht'
    have htq : E*t.d < t.A*(E+B-D) := by
      apply lt_of_mul_lt_mul_left _ h.pos.le
      have he' := h.ep
      have hp' := t.pos
      linear_combination E*ht' + t.A*hlt
    exact t.update (all t ht') ((t.comparison s (all t ht')).2 htq) ht hd he

theorem start (hf : border P = f) (hfn : f ≠ 0) (hu : u ≠ 0)
    (hn : (n:ℤ) = E+F-c) (hw : localJac E F P Q = MvPolynomial.C u*x K^n) :
    h.Final := by
  have hj := (layer_x_pow (K := K) 0 1 n).C_mul hu
  rw [← hw] at hj
  have hw' := rebase hj (E+F)
  rw [hn,show 0+1*(E+F-(E+F-c)) = 0+c by ring] at hw'
  have hq : Q ≠ 0 := fun hz => hj.top.nonzero (by simp [hz,localJac,radial])
  obtain ⟨B,g,k⟩ := layer_exists 0 1 F hq
  refine h.halt (Q := Q) (F := F) (B := B) (D := 0)
    ⟨g,_,layer_border hf hfn E,k,hw',by simpa using rowRel_C E f u⟩ ?_
  intro t _
  unfold Follows
  rw [hw,← hn]
  exact (t.tracks_const n).scale hu

end Ray

end J2.Small360
