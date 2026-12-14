module

public import J2.TwoForty.Eleven.System

/-! # Linearity of the two corrections and of finite division -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

variable {R : Type*} [CommRing R] {a b : R} {p q r : Params R} {f g h : Seq R}
    {x y z u v w : R} {n i j : ℕ}


def combine (a b : R) (p q : Params R) : Params R :=
  ⟨fun i => a*p.main i+b*q.main i,a*p.u+b*q.u,a*p.v+b*q.v,a*p.s+b*q.s⟩

def Mix (a b x y z : R) := z = a*x+b*y

theorem Mix.add (h : Mix a b x y z) (t : Mix a b u v w) : Mix a b (x+u) (y+v) (z+w) := by
  unfold Mix at *; rw [h,t]; ring

theorem Mix.sub (h : Mix a b x y z) (t : Mix a b u v w) : Mix a b (x-u) (y-v) (z-w) := by
  unfold Mix at *; rw [h,t]; ring

theorem Mix.mul (h : Mix a b x y z) (c : R) : Mix a b (c*x) (c*y) (c*z) := by
  unfold Mix at *; rw [h]; ring

theorem Mix.right (h : Mix a b x y z) (c : R) : Mix a b (x*c) (y*c) (z*c) := by
  unfold Mix at *; rw [h]; ring

theorem Mix.sum (t : ∀ i, Mix a b (f i) (g i) (h i)) :
    Mix a b (∑ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, g i)
      (∑ i ∈ Finset.range n, h i) := by
  unfold Mix at *
  simp only [t,Finset.mul_sum,Finset.sum_add_distrib]

theorem Mix.left_conv (t : ∀ i, Mix a b (f i) (g i) (h i)) (k : Seq R) (j : ℕ) :
    Mix a b (conv k f j) (conv k g j) (conv k h j) :=
  Mix.sum fun _ => (t _).mul _

theorem Mix.right_conv (t : ∀ i, Mix a b (f i) (g i) (h i)) (k : Seq R) (j : ℕ) :
    Mix a b (conv f k j) (conv g k j) (conv h k j) :=
  Mix.sum fun _ => (t _).right _

theorem Mix.solve (t : ∀ i, Mix a b (f i) (g i) (h i)) (k : Seq R) (j : ℕ) :
    Mix a b (solve k f j) (solve k g j) (solve k h j) := by
  suffices ∀ n i, Mix a b (divide k f n i) (divide k g n i) (divide k h n i) from this _ _
  intro n
  induction n with
  | zero => simp [Mix,divide]
  | succ n ih => exact fun i => (t i).sub (Mix.sum fun l => (ih l).mul _)

theorem two_mix (n : ℕ) (f : Seq R) (p q : Params R) (a b : R) (i : ℕ) :
    Mix a b (rowTwo n f p i) (rowTwo n f q i) (rowTwo n f (combine a b p q) i) := by
  exact Mix.add ((show Mix a b p.s q.s (combine a b p q).s from rfl).mul _)
    (Mix.sum fun j => (show Mix a b (p.main j) (q.main j) ((combine a b p q).main j) from rfl).mul _)

theorem three_mix (n : ℕ) (f : Seq R) (p q : Params R) (a b : R) (i : ℕ) :
    Mix a b (rowThree n f p i) (rowThree n f q i) (rowThree n f (combine a b p q) i) := by
  have hu : Mix a b p.u q.u (combine a b p q).u := rfl
  have hv : Mix a b p.v q.v (combine a b p q).v := rfl
  have hs : Mix a b p.s q.s (combine a b p q).s := rfl
  exact ((((hu.mul _).add (hv.mul _)).mul _).add ((two_mix n f p q a b i).mul _)).sub (hs.mul _)

theorem high_mix (f : Seq R) (p q : Params R) (a b : R) (i : ℕ) :
    Mix a b (high f p i) (high f q i) (high f (combine a b p q) i) := by
  apply Mix.sum
  intro j
  split
  · exact (show Mix a b (p.main j) (q.main j) ((combine a b p q).main j) from rfl).mul _
  simp [Mix]

theorem Conditions.combine_ok (hp : Conditions f p) (hq : Conditions f q) (a b : R) :
    Conditions f (combine a b p q) := by
  constructor
  · intro i hi hi'
    rw [show _ = _ from high_mix f p q a b i,hp.above i hi hi',hq.above i hi hi']
    ring
  · rw [show _ = _ from two_mix 3 f p q a b 0,hp.two,hq.two,combine]; ring
  · rw [show _ = _ from three_mix 3 f p q a b 0,hp.three,hq.three,combine]; ring

structure FourMix (a b : R) (P Q T : Four R) : Prop where
  eq₁ : Q.a = P.a
  eq₂ : Q.b = P.b
  eq₃ : T.a = P.a
  eq₄ : T.b = P.b
  mid : ∀ i, Mix a b (P.c i) (Q.c i) (T.c i)
  last : ∀ i, Mix a b (P.d i) (Q.d i) (T.d i)

variable {P Q T U V W : Four R}

theorem mix_series (n : ℕ) (f : Seq R) (p q : Params R) (a b : R) :
    FourMix a b (series n f p) (series n f q) (series n f (combine a b p q)) :=
  ⟨rfl,rfl,rfl,rfl,two_mix n f p q a b,three_mix n f p q a b⟩

theorem FourMix.times_ok (h : FourMix a b P Q T) (k : FourMix a b U V W) (s : Mix a b x y z) :
    FourMix a b (times x P U) (times y Q V) (times z T W) := by
  have hc (i) := Mix.left_conv k.mid P.b i
  have hd (i) := Mix.right_conv h.mid U.b i
  constructor <;> simp only [times,h.eq₁,h.eq₂,h.eq₃,h.eq₄,k.eq₁,k.eq₂,k.eq₃,k.eq₄]
  · exact fun i => ((Mix.left_conv k.mid P.a i).add ((s.mul 10).right _)).add
      (Mix.right_conv h.mid U.a i)
  · exact fun i => (((Mix.left_conv k.last P.a i).add ((hc i).mul 12)).add ((hd i).mul 12)).add
      (Mix.right_conv h.last U.a i)

theorem FourMix.quotient_ok (h : FourMix a b P Q T) (k : FourMix a b U V W) (s : Mix a b x y z) :
    FourMix a b (quotient x P U) (quotient y Q V) (quotient z T W) := by
  let A := solve P.a U.a
  let B := solve P.a (fun i => U.b i-conv P.b A i)
  have hc (i) := Mix.solve (fun j => ((k.mid j).sub ((s.mul 10).right (conv P.b B j))).sub
    (Mix.right_conv h.mid A j)) P.a i
  constructor <;> simp only [quotient,h.eq₁,h.eq₂,h.eq₃,h.eq₄,k.eq₁,k.eq₂,k.eq₃,k.eq₄]
  · exact hc
  · exact fun i => Mix.solve (fun j => (((k.last j).sub ((Mix.left_conv hc P.b j).mul 12)).sub
      ((Mix.right_conv h.mid B j).mul 12)).sub (Mix.right_conv h.last A j)) P.a i

def triple (a b : R) (u v : R × R × R) :=
  (a*u.1+b*v.1,a*u.2.1+b*v.2.1,a*u.2.2+b*v.2.2)

theorem read_mix (f g : Seq R) (p q : Params R) (a b : R) :
    read f g (combine a b p q) = triple a b (read f g p) (read f g q) := by
  have h := mix_series 3 f p q a b
  have k := mix_series 4 g p q a b
  have s : Mix a b p.s q.s (combine a b p q).s := rfl
  have hc := h.quotient_ok k s
  have hd := k.quotient_ok (h.times_ok h s) s
  exact Prod.ext (hc.mid 4) (Prod.ext (hc.last 4) (hd.last 7))

theorem System.scaled (s : System f g p) (a : R) : System f g (combine a 0 p p) :=
  ⟨s.1.combine_ok s.1 a 0,by rw [read_mix,s.2]; simp [triple]⟩

end J2.TwoForty.AtEleven
