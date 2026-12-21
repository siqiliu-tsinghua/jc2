module

public import J2.ThreeNinetyOne.Eleven.ShortHigh
public import J2.ThreeNinetyOne.Eleven.SepticPattern
import J2.ThreeNinetyOne.Eleven.ThirteenDualZoom

/-! # The residual velocity and the residual gap both vanish -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

namespace Edge

theorem full [CharP K 7] {q : ℕ → K} (hy : ∀ i < 10, value q y₂ i = 0) :
    ∀ j < 7, q j = 0 := by
  have hz (i) (hi : i < 10) : q (y₂ i).1 = 0 := by
    apply (mul_eq_zero.mp (hy i hi)).resolve_left
    apply char_ne
    interval_cases i <;> decide
  intro j hj
  interval_cases j
  · exact hz 3 (by decide)
  · exact hz 4 (by decide)
  · exact hz 5 (by decide)
  · exact hz 6 (by decide)
  · exact hz 0 (by decide)
  · exact hz 1 (by decide)
  exact hz 2 (by decide)

theorem impossible [CharP (ResidueField O) 7] (hh : Pattern O false 10 (high2 h.coeff))
    (hy : ∀ i < 10, Red O (d*high2 h.coeff i) (value x y₂ i)) (hj : j < 7) (hx : x j ≠ 0) :
    False := by
  have he (i) (hi : i < 10) :
      value x y₂ i = value x y₂ 0*Septic.Test.weightAt false i := by
    obtain ⟨c,hc,hu⟩ := hh i hi
    exact (hy i hi).eq ((hy 0 (by decide)).mul hc) (by rw [hu,mul_assoc])
  have h₀ : value x y₂ 0 = 0 := by
    have h : value x y₂ 0 = value x y₂ 0*2 := he 7 (by decide)
    linear_combination -h
  exact hx (full (fun i hi => by rw [he i hi,h₀,zero_mul]) j hj)

end Edge

variable [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]

theorem no_pattern (hs : Split O f r t) (fr : Frame O f g δ P Q D)
    (ht : Roots O h r t l w δ P H) (hn : D ≠ 0) :
    ¬ Pattern O false 10 (high2 h.coeff) := by
  intro hh
  obtain ⟨d,x,_,_,hp,j,hj,hx⟩ := Thirteen.Dual.weigh (Edge.data r) (fun _ => 1)
    (fun _ hi => Edge.small hs hi) (fun _ _ => Nat.one_pos)
    ⟨0,by decide,by norm_num [Edge.data]⟩
  have hb : Edge.Bound O r d x := ⟨fun i hi => by simpa using hp i hi⟩
  exact Edge.impossible hh (fun _ hi => ht.high hb fr hs hn hi) hj hx

theorem velocity {s : K[X]} {P' : Polynomial (ResidueField O)} (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = L 1^7) (hs : Split O f r t) (fr : Frame O f g δ P Q D)
    (y : Source O f g s (v/u) (z/u^2) c e)
    (ht : Roots O s r t l w δ P P') (hn : D ≠ 0) : V = 0 ∧ Z = 0 := by
  have hh : Match (Red O) 49 h.coeff (Septic.model (ResidueField O) false) := by
    intro i hi
    simpa only [(Septic.root_shape (tall:=false) x hf).coeff hi,Septic.model_eq] using x.root.coeff i
  have ha := same_root (by norm_num) x.unit y.sys.one (x.fourth.trans y.fourth.symm)
  have hi : Tangent.Match Eq 49 h.coeff s.coeff := fun _ hi => ha.coeff hi
  have he : ¬ Pattern O false 10 (high2 h.coeff) := by
    intro hx
    apply no_pattern hs fr ht hn
    intro i hi'
    rw [← (eq_rules K).far2 hi i hi',← (eq_rules K).far2 hi 0 (by decide)]
    exact hx i hi'
  have hv : V = 0 := by
    by_contra hu
    exact he (patterns x hh hu).1
  refine ⟨hv,?_⟩
  by_contra hz
  exact he (pattern₂ x hh (by simpa [hv] using hz))

structure Stage (O : ValuationSubring K) (f g h r t l w : K[X]) (v z c e δ : K)
    (P Q H : Polynomial (ResidueField O)) (D : ResidueField O) : Prop where
  source : Source O f g h v z c e
  split : Split O f r t
  frame : Frame O f g δ P Q D
  roots : Roots O h r t l w δ P H
  nz : D ≠ 0
  vel : Red O v 0
  gap : Red O z 0

theorem stage (x : Lifted O f g h u v z F G H U V Z) (hf : F = L 1^7) :
    ∃ f g h r t l w v z c e δ P Q H D, Stage O f g h r t l w v z c e δ P Q H D := by
  obtain ⟨f,g,h,v,z,r,t,x,hs⟩ := prepare x hf
  obtain ⟨s,c,e,y⟩ := source x hf
  obtain ⟨δ,P,Q,D,fr⟩ := choose y
  obtain ⟨l,w,H',ht⟩ := hs.roots fr y
  have hn := fr.nonzero y
  obtain ⟨hv,hz⟩ := velocity x hf hs fr y ht hn
  have hu : U ≠ 0 := x.active.resolve_right (by simp [hv,hz])
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,y,hs,fr,ht,hn,
    by simpa [hv,div_eq_mul_inv] using x.rv.mul (x.ru.inv hu),
    by simpa [hz,div_eq_mul_inv] using x.rz.mul ((x.ru.pow 2).inv (pow_ne_zero _ hu))⟩

end Short

end J2.ThreeNinetyOne.Eleven
