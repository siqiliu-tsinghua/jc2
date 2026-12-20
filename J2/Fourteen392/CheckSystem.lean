module

public import J2.Fourteen392.System

/-! # 九行矩阵在商中逐列计算的正确性 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

variable [CharP K 29]
  {P : Shape (Elem c)} {p : Shape K} {U T A : Elem c} {u t a : K}
  {F G : Row (Elem c)} {f g : Row K} {L N : Face (Elem c)} {l v : Face K}

theorem OnRow.conv_ok (hf : OnRow x F f) (hg : OnRow x G g) (h : Sound c x) :
    OnRow x (conv F G) (conv f g) := by
  intro n
  unfold conv
  apply rep_combine h
  exact fun i => (hf i).mul (hg (n-i)) h

theorem OnRow.tick_ok (hf : OnRow x F f) (h : Sound c x) :
    OnRow x (tick F) (tick f) := fun i => (Rep.nat _ i).mul (hf i) h

theorem OnRow.stroke_ok (hf : OnRow x F f) (hg : OnRow x G g) (h : Sound c x) :
    OnRow x (stroke F G) (stroke f g) := by
  have ha := hf.conv_ok (hg.tick_ok h) h
  have hb : OnRow x (fun j => num 10*F j + num 3*tick F j)
      (fun j => num 10*f j + num 3*tick f j) :=
    fun j => ((Rep.nat x 10).mul (hf j) h).add ((Rep.nat x 3).mul (hf.tick_ok h j) h) h
  have he := hb.conv_ok hg h
  intro n
  unfold stroke
  refine (Rep.nat x 3).mul (hf.conv_ok ?_ h n) h
  exact fun i => (ha i).sub (he i) h

theorem rep_bin (h : Sound c x) (ht : Rep x T t) (j : ℕ) :
    OnRow x (bin T j) (bin t j) := fun i =>
  (ht.pow (j-i) h).mul (Rep.nat x (j.choose i)) h

theorem OnShape.shifted_ok (hp : OnShape x P p) (ht : Rep x T t) (hu : Rep x U u)
    (h : Sound c x) : OnRow x (shifted P T U) (shifted p t u) := by
  intro i
  exact hu.mul ((((hp.c.mul (rep_bin h ht 0 i) h).add
    (hp.b.mul (rep_bin h ht 1 i) h) h).add
    (hp.a.mul (rep_bin h ht 2 i) h) h).add (hp.e.mul (rep_bin h ht 3 i) h) h) h

theorem rep_square (h : Sound c x) (ht : Rep x T t) :
    OnRow x (square T) (square t) :=
  rep_bin h (((Rep.nat x 2).mul ht h).sub (Rep.nat x 1) h) 2

theorem OnShape.stem_ok (hp : OnShape x P p) (ht : Rep x T t) (hu : Rep x U u)
    (h : Sound c x) : OnRow x (stem P T U) (stem p t u) :=
  (rep_square h ht).conv_ok (hp.shifted_ok ht hu h) h

theorem OnShape.front_ok (hp : OnShape x P p) (ht : Rep x T t) (hu : Rep x U u)
    (h : Sound c x) : OnRow x (front P T U) (front p t u) :=
  (rep_square h ht).conv_ok (hp.stem_ok ht hu h) h

theorem rep_mon (h : Sound c x) (ht : Rep x T t) (ha : Rep x A a) (j : ℕ) :
    OnRow x (mon T A j) (mon t a j) := by
  intro i
  unfold mon
  split
  · exact ha.mul (rep_bin h ht j i) h
  · exact Rep.nat x 0

theorem OnShape.wave_ok (hp : OnShape x P p) (ht : Rep x T t) (hu : Rep x U u)
    (ha : Rep x A a) (h : Sound c x) (j : ℕ) :
    OnRow x (wave P T U A j) (wave p t u a j) :=
  (hp.front_ok ht hu h).stroke_ok ((hp.stem_ok ht hu h).conv_ok (rep_mon h ht ha j) h) h

structure OnFace (x : K) (L : Face (Elem c)) (l : Face K) : Prop where
  p : OnShape x L.p l.p
  r : Rep x L.r l.r
  u : Rep x L.u l.u
  μ : Rep x L.μ l.μ
  z : Rep x L.z l.z
  δ : Rep x L.δ l.δ

theorem OnFace.low (hl : OnFace x L l) (h : Sound c x) (n) (hn : n ≤ 1) :
    OnRow x (L.low n) (l.low n) := fun j =>
  (hl.p.wave_ok hl.r hl.u hl.μ h j n).sub
    (rep_w h hl.z (rep_pick x 8 j) (hl.p.front_ok hl.r hl.u h) n hn) h

theorem OnFace.high (hl : OnFace x L l) (h : Sound c x) (n) (hn : n ≤ 4) :
    OnRow x (L.high n) (l.high n) := fun j =>
  rep_u h hl.z (rep_pick x 8 j) (hl.p.front_ok hl.r hl.u h) (hl.p.wave_ok hl.r hl.u hl.μ h j)
    (hl.δ.mul (rep_pick x 7 j) h) n hn

theorem OnFace.moment (hl : OnFace x L l) (hn : OnFace x N v) (hu : Rep x U u)
    (ha : Rep x A a) (h : Sound c x) (i : ℕ) :
    OnRow x (momentRow L N U A i) (momentRow l v u a i) := by
  intro j
  unfold momentRow
  refine ((ha.pow 3 h).mul ((hl.high h (4-i) (by omega) j).add (rep_pick x (9+i) j) h) h).add
    (hu.mul (rep_combine h ?_ (i+1)) h) h
  exact fun k => (Rep.nat x (i.choose k)).mul (hn.high h (4-k) (by omega) j) h

theorem OnFace.sides_ok (hl : OnFace x L l) (hn : OnFace x N v) (hu : Rep x U u)
    (ha : Rep x A a) (h : Sound c x) : OnTable x (sides L N U A) (sides l v u a) := by
  intro i
  match i with
  | 0 => exact hl.low h 0 (by decide)
  | 1 => exact hl.low h 1 (by decide)
  | 2 => exact hn.low h 0 (by decide)
  | 3 => exact hn.low h 1 (by decide)
  | 4 => exact hl.moment hn hu ha h 1
  | 5 => exact hl.moment hn hu ha h 0
  | 6 => exact hl.moment hn hu ha h 3
  | 7 => exact hl.moment hn hu ha h 2
  | k+8 => exact hl.moment hn hu ha h 4

theorem OnShape.system_ok {Z W Y : Elem c} {z w y : K} (hp : OnShape x P p)
    (hu : Rep x U u) (hz : Rep x Z z) (hw : Rep x W w) (ht : Rep x T t)
    (hy : Rep x Y y) (ha : Rep x A a) (h : Sound c x) :
    OnTable x (system P U Z W T Y A) (system p u z w t y a) := by
  unfold system
  apply OnFace.sides_ok _ _ ht ha h
  · exact ⟨hp,Rep.nat x 0,hu,Rep.nat x 1,hz,Rep.nat x 1⟩
  · exact ⟨hp,Rep.nat x 1,hy.mul hu h,ha,hw,(hy.pow 2 h).mul (ha.pow 4 h) h⟩

end J2.Fourteen392.Place
