module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncProof
public import J2.ThreeNinetyOne.Eleven.ThirteenSyncTrack

/-! # Sixteen residual coordinates in the equal-velocity case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Tangent Single Check.Packed Check.LinearMod
namespace Sync

variable {x : ℕ → ResidueField O} {w t : K}

def response (x : ℕ → K) := action 16 (packed values) x

theorem unit_rows : ∀ i : Fin 6, ∀ j : Fin 16,
    packed values (63+i.val) j = identity i j := by decide +kernel

theorem coordinate (y : ℕ → K) (hi : i < 6) : response y (63+i) = y i := by
  have he : response y (63+i) = action 16 identity y i := by
    unfold response action
    refine Finset.sum_congr rfl fun j hj => ?_
    have hr : packed values (63+i) j = identity i j :=
      unit_rows ⟨i,hi⟩ ⟨j,Finset.mem_range.mp hj⟩
    rw [hr]
  rw [he]
  simp [action,identity,show i < 16 by omega]

structure Scaled (O : ValuationSubring K) (h : K[X]) (w z q t a b d : K)
    (x : ℕ → ResidueField O) : Prop where
  active : ∃ i < 16, x i ≠ 0
  w₂ : Red O (d*w^2) (x 0)
  t₂ : Red O (d*t^2) (x 1)
  wt : Red O (d*(w*t)) (x 2)
  qt : Red O (d*(q*t)) (x 3)
  left : Red O (d*a) (x 4)
  right : Red O (d*b) (x 5)
  read : ∀ i < 63, Red O (d*adjusted h.coeff (1+w) z t i) (response x i)

variable [CharP (ResidueField O) 7]

theorem scale [CharZero K] [IsAlgClosed K] (y : Base O h w z c e q t) (a b : K) :
    ∃ d, ∃ x : ℕ → ResidueField O, Scaled O h w z q t a b d x := by
  obtain ⟨d,x,hr,hn⟩ := Single.nontrivial (errors h (point w q t) z a b) (by decide : 0 < 62) rfl O
  have fr := frame y.rw₀ y.rq y.rt hr
  have eqs (i : ℕ) (hi : i < 46) : action 62 (packed original) x i = 0 := by
    have ht := track_eqs y fr hr (selected i) (indices ⟨i,hi⟩)
    have hc : Septic.Cut.Valid 62 generators kept (table (selected i)) (original i) :=
      Main.entries ⟨i,hi⟩
    exact (Septic.Cut.assess ht (window fr) hc).of_eq_zero (mul_zero _)
  obtain ⟨u,hu,he⟩ := Septic.Cut.coordinates (k:=46) (m:=16)
    (a:=inverse) (b:=original) (c:=values) (l':=69) (s:=obs)
    (fun i => Inverse.entries i) (fun i => Observed.entries i) eqs hn
  have hx (i : ℕ) (hi : i < 6) : x (i+1) = u i := by
    have hc : Septic.Cut.Aligned 62 (Tangent.axis (i+1)) (obs (63+i)) := axes ⟨i,hi⟩
    exact ((Septic.Cut.read hc (Packs.axis x (by omega))).symm.trans
      (he _ (by omega))).trans (coordinate u hi)
  obtain ⟨hw,ht,hwt,hqt⟩ := products fr
  refine ⟨d,u,hu,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← hx 0 (by decide)]; exact hw
  · rw [← hx 1 (by decide)]; exact ht
  · rw [← hx 2 (by decide)]; exact hwt
  · rw [← hx 3 (by decide)]; exact hqt
  · rw [← hx 4 (by decide)]; exact hr 5 (by decide)
  · rw [← hx 5 (by decide)]; exact hr 6 (by decide)
  intro i hi
  rw [response,← he i (by omega)]
  have hc : Septic.Cut.Valid 62 generators kept (outputs i) (obs i) := Responses.entries ⟨i,hi⟩
  exact Septic.Cut.assess (compatible (Wide.rules fr) (inputs y.root y.sys.one fr hr)
    (velocity fr) (difference fr y.rz hr) (variation fr) i hi) (window fr) hc

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
