module

public import J2.SevenOrbit.Reverse

/-! # Reading the corrected cusp in a terminal chart at infinity -/

@[expose] public section
noncomputable section
namespace J2.SevenOrbit
open Polynomial Residue Pivot

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : Polynomial K}
  {J z α β : K} {A : ℤ} {k : ℕ}
variable {a b c w : K}

structure Width (P Q : Plane K) (z : K) : Prop where
  p : Bound (inward 1 1) (center z P) (-32)
  q : Bound (inward 1 1) (center z Q) (-48)

namespace Width

variable (h : Width P Q z)
include h

theorem left (a : K) : Bound (inward 1 1) (center z (backLeft a P)) (-32) ∧
    move z 1 1 32 (backLeft a P) = move z 1 1 32 P + MvPolynomial.C a := by
  unfold move backLeft
  rw [map_add,map_mul,map_pow,show center z (x K) = x K from subst_x _ _,
    show center z (MvPolynomial.C a) = MvPolynomial.C a from subst_C _ _ _]
  refine ⟨h.p.add (((bound_x K _).pow 32).C_mul a),?_⟩
  rw [map_add,reindex_C_mul,index_x (n := 0) (by decide),pow_zero,mul_one]

theorem right (b c : K) : Bound (inward 1 1) (center z (backRight b c P Q)) (-48) ∧
    move z 1 1 48 (backRight b c P Q) =
      move z 1 1 48 Q - MvPolynomial.C b*move z 1 1 32 P - MvPolynomial.C c := by
  unfold move backRight
  simp only [map_sub,map_mul,map_pow,show center z (x K) = x K from subst_x _ _,
    show ∀ a : K, center z (MvPolynomial.C a) = MvPolynomial.C a from fun a => subst_C _ _ _]
  have hp : Bound (inward 1 1) (x K^16) (-16) := (bound_x K _).pow 16
  refine ⟨(h.q.sub ((hp.mul h.p).C_mul b)).sub (((bound_x K _).pow 48).C_mul c),?_⟩
  have ht := hp.reindex_mul h.p 1
  rw [index_x (n := 0) (by decide),pow_zero,one_mul] at ht
  rw [reindex_C_mul,reindex_C_mul,index_x (n := 0) (by decide),pow_zero,mul_one]
  erw [ht]
  rfl

theorem lower (a b c : K) : Bound (inward 1 1) (center z (delta a b c P Q)) (-96) := by
  rw [delta,map_sub,map_pow,map_pow]
  exact ((h.right b c).1.pow 2).sub ((h.left a).1.pow 3)

theorem read (a b c : K) :
    border (move z 1 1 96 (delta a b c P Q)) =
    (border (move z 1 1 48 Q) - C b*border (move z 1 1 32 P) - C c)^2 -
      (border (move z 1 1 32 P) + C a)^3 := by
  obtain ⟨hp,he⟩ := h.left a
  obtain ⟨hq,hf⟩ := h.right b c
  have ht : move z 1 1 96 (delta a b c P Q) =
      move z 1 1 48 (backRight b c P Q)^2 - move z 1 1 32 (backLeft a P)^3 := by
    rw [move,delta,map_sub,map_pow,map_pow,map_sub]
    exact congrArg₂ (· - ·) (hq.reindex_pow 1 2) (hp.reindex_pow 1 3)
  rw [ht,he,hf]
  simp

end Width

structure Jet (P Q : Plane K) : Prop where
  left : (border P).natDegree = 32
  right : (border Q).natDegree = 48
  equation : ∃ J : K, J ≠ 0 ∧ jac P Q = MvPolynomial.C J*x K^1
  cusp : ∃ a b c : K, ((border Q-C b*border P-C c)^2-(border P+C a)^3).natDegree ≤ 32

variable [CharZero K] [IsAlgClosed K]

theorem Model.widthAt (h : Model P Q f z w J) (ht : a = w ∨ a = -w) :
    Width (retreat 1 2 64 P) (retreat 1 2 96 Q) a := by
  obtain ⟨hp,hq⟩ := width32 (h.ordP a ht) h.source h.source_ne
  exact ⟨hp,hq⟩

theorem Model.jet (h : Model P Q f z w J) (ht : a = w ∨ a = -w) :
    Jet (move a 1 1 32 (retreat 1 2 64 P)) (move a 1 1 48 (retreat 1 2 96 Q)) := by
  have hw := h.widthAt ht
  have hu : -a = w ∨ -a = -w := by rcases ht with rfl|rfl <;> simp
  have hn : a ≠ 0 := by rcases ht with rfl|rfl <;> simp [h.wn]
  have he := move_source (a := 1) (b := 1) (m := 32) (n := 48) hw.p hw.q h.source
    (E' := 0) (D' := 0) (j := 2) rfl rfl rfl
  refine ⟨move_degree (a := 1) (b := 1) (m := 32) hw.p (by decide) (by decide)
      (h.ordP a ht) (by decide) rfl,
    move_degree (a := 1) (b := 1) (m := 48) hw.q (by decide) (by decide)
      (h.ordQ a ht) (by decide) rfl,
    ⟨_,neg_ne_zero.mpr (mul_ne_zero (by norm_num) h.source_ne),Pivot.ordinary (n := 1) he⟩,?_⟩
  obtain ⟨l,t,u,hc⟩ := h.cusp
  have hd := reverse_cap h.backP h.backQ hc
  have hb := degree_two (D := 128) (N := 96) (neg_ne_self.mpr hn).symm hd
    (hw.lower l t u) ((h.widthAt hu).lower l t u)
  rw [hw.read] at hb
  exact ⟨l,t,u,hb⟩

end J2.SevenOrbit
