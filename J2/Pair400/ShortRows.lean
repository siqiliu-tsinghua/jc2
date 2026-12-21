module

public import J2.TwoTwenty.Projective

/-! # 消去常数共振参数后的六行条件 -/

@[expose] public section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]
    {n v : R} {p : Coords R} {k l : ℕ → R}

def sixRow (n v : R) (k : ℕ → R) (p : Coords R) (i : ℕ) :=
  start n p (i+2)*k (i+2)+(middle n v p (i+1)+p.c)*k (i+1)+p.y*endTerm v i*k i

/-- Here c has weight one, and the seventh coordinate l is identically zero. -/
structure ShortRows (n v : R) (k : ℕ → R) (p : Coords R) : Prop where
  empty : p.l = 0
  square : p.m*p.y = p.u^2
  zero : start n p 0 = 0
  one : start n p 1*k 1+(middle n v p 0+p.c) = 0
  rows : ∀ i < 4, sixRow n v k p i = 0

namespace ShortRows

theorem congr (hw : ShortRows n v k p) (h : ∀ i < 6, k i = l i) :
    ShortRows n v l p := by
  refine ⟨hw.empty,hw.square,hw.zero,by rw [← h 1 (by decide),hw.one],?_⟩
  intro i hi
  rw [sixRow,← h _ (by omega),← h _ (by omega),← h _ (by omega)]
  exact hw.rows i hi

theorem sixRow_map (φ : R →+* S) (i : ℕ) :
    sixRow (φ n) (φ v) (φ ∘ k) (p.map φ) i = φ (sixRow n v k p i) := by
  simp only [sixRow,Coords.map,Function.comp_apply,start,headTerm,middle,midTerm,endTerm,
    map_add,map_sub,map_mul,map_one,map_ofNat,map_natCast]

theorem map (hw : ShortRows n v k p) (φ : R →+* S) :
    ShortRows (φ n) (φ v) (φ ∘ k) (p.map φ) := by
  refine ⟨show φ p.l = 0 by rw [hw.empty,map_zero],?_,?_,?_,?_⟩
  · change φ p.m*φ p.y=(φ p.u)^2
    rw [← map_mul,hw.square,map_pow]
  · rw [← map_zero φ,start_map,hw.zero]
  · simpa only [← start_map,← middle_map,map_one,map_zero,map_add,map_mul,Function.comp_apply,
      Coords.map] using congrArg φ hw.one
  · intro i hi
    rw [sixRow_map,hw.rows i hi,map_zero]

theorem of_map (φ : R →+* S) (hi : Function.Injective φ)
    (hw : ShortRows (φ n) (φ v) (φ ∘ k) (p.map φ)) :
    ShortRows n v k p := by
  refine ⟨hi (by rw [map_zero]; exact hw.empty),hi ?_,hi ?_,hi ?_,?_⟩
  · rw [map_mul,map_pow]
    exact hw.square
  · rw [← start_map,map_zero,hw.zero]
  · rw [map_add,map_mul,map_add,← start_map,← middle_map,map_one,map_zero]
    exact hw.one
  · intro i hlt
    exact hi (by rw [← sixRow_map,map_zero,hw.rows i hlt])

theorem scale (hw : ShortRows n v k p) (d : R) : ShortRows n v k (p.scale d) := by
  refine ⟨by simp [Coords.scale,hw.empty],?_,?_,?_,?_⟩
  · simp only [Coords.scale]
    linear_combination d^2*hw.square
  · have hh := hw.zero
    unfold start at hh
    simp only [start,Coords.scale]
    linear_combination d*hh
  · have hh := hw.one
    unfold start middle at hh
    simp only [start,middle,Coords.scale]
    linear_combination d*hh
  · intro i hi
    have hh := hw.rows i hi
    simp only [sixRow,start,middle,Coords.scale] at hh ⊢
    linear_combination d*hh

end ShortRows

variable {K : Type*} [Field K] {u w d : K} {x : ℕ → K}

def Feasible (u w : K) (x : ℕ → K) := ∃ q : Coords K, q.active ∧ ShortRows u w x q

theorem Feasible.turn (hw : Feasible u w x) (hd : d ≠ 0) : Feasible u w (weights d x) := by
  obtain ⟨q,hq,hs⟩ := hw
  let r : Coords K := {q.turn d with c := q.c*d}
  have hr : r.active := by simpa [r,Coords.active,Coords.turn,hd] using hq
  refine ⟨r,hr,by simp [r,Coords.turn,hs.empty],?_,hs.zero,?_,?_⟩
  · simp only [r,Coords.turn]
    linear_combination d^2*hs.square
  · have hh := hs.one
    simp only [r,Coords.turn,start,middle,weights] at hh ⊢
    linear_combination d*hh
  · intro i hi
    have hh := hs.rows i hi
    simp only [sixRow,r,Coords.turn,start,middle,weights,pow_add] at hh ⊢
    linear_combination d^i*d^2*hh

theorem Feasible.congr {y : ℕ → K} (hw : Feasible u w x) (h : ∀ i < 6, x i = y i) :
    Feasible u w y := by
  obtain ⟨q,hq,hs⟩ := hw
  exact ⟨_,hq,hs.congr h⟩
end J2.Pair400
