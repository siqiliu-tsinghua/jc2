module

public import J2.FourHundred.QuarticOrbitFork
public import J2.FourHundred.Table
public import J2.MomentOrder.Separate
public import J2.Opposite.Count
public import J2.RatioMoment.Balance
import J2.Residue.Single
import J2.Residue.Prepare

/-! # The first surviving coefficient and the horizontal bound for the fourfold orbit -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.QuarticOrbit
open Polynomial Residue Poles MomentOrder PairColumns
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

/-- Vanishing below order `i` forces simultaneous vanishing at `i` for the
first `d` monomials whenever `21+d ≤ i`. -/
def Pressure (P Q : Plane K) (f : K[X]) : Prop :=
  ∀ {i d : ℕ}, i ≤ 31 → 21+d ≤ i →
    (∀ p < d, ∀ j < i, ∀ v, Probe (P^2) (y K^p*Q) (f^4) 80 512 j v → v = 0) →
    ∀ p < d, Probe (P^2) (y K^p*Q) (f^4) 80 512 i 0

structure Scene (P Q : Plane K) (f L : K[X]) (J : K) : Prop extends
    Face 2 5 20 7 20 P Q f J where
  orbit : Orbits f L 3 2
  masses : Opposite.masses L = [4,2]
  pressure : Pressure P Q f

omit [CharZero K] [IsAlgClosed K] in
theorem top_power (h : Face 2 5 20 7 20 P Q f J) : border (P^2) = f^4 := by
  rw [map_pow,h.first,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem numerator (h : Face 2 5 20 7 20 P Q f J) (u : Piece (P^2) G B R 80 512) :
    border B = f^4 :=
  u.border_of_degree (by decide) (h.monic.pow 4) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,top_power h])

theorem push (hh : Horizontal R S T 2 5 60 20) (hc : Centered R S 2 5 60 20 60)
    (h : Face 2 5 20 7 20 P Q f J)
    (hs : Series (R^2) (S^1) (P^2) (Q^1) (2*(2*20)) 10 3 30) :
    Pressure P Q f := by
  intro i d hi hd hp
  have hr (p : ℕ) (hl : p < d) : NullResidue (R^2) (y K^p*S^1) (2*(2*20)) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      refine RatioMoment.only hh (by decide) (hh.only_center hc (by decide)) (hh.order_zero hc)
        (by decide) (by decide) (Below.of_monomials fun l hlt => ih l hlt (by omega)) hs
        (by decide) (by omega : i < 512) (by omega) ?_
      intro B W u
      rw [pow_one Q] at u
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [slice_coeff]
      exact hp p hl j hj _ ⟨_,_,u,numerator h u,rfl⟩
  intro p hl
  have u := hs.read (hr p hl) (by decide) (by
    rw [(hh.minimal.horizontal hh.left).bound.slice_pow]
    exact pow_ne_zero _ hh.top_orders.1)
    (by omega : i < 512)
  rw [pow_one Q] at u
  obtain ⟨B,W,hw,he⟩ := u
  exact ⟨_,_,hw,numerator h hw,he⟩

theorem input (g : Routed P Q H z 2 5 60 20 60 20 10 3 20 7 4 ⟨60,20,[]⟩) :
    ∃ U V : Plane K, ∃ f L J, Scene U V f L J := by
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have ht := g.toBranch.column_positions ho
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 60 20 10 3 20 7 4).corners 2 5 = [(0,[4,2])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hc
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,J,h,hs⟩ := RatioMoment.series g.toBranch (hT.minimal.horizontal hT.left)
    (n:=2) (p:=1) (e:=30) (by decide) rfl
  have hd := ho.orbits.total
  rw [GD.unit_degree g.row_ne,g.row_degree,hc.1] at hd
  rw [show 20-3*L.natDegree = 2 by omega] at ht
  exact ⟨_,_,_,_,_,h,ht,hc.2,push hT g.centered h hs⟩

omit [CharZero K] [IsAlgClosed K] in
theorem probes (h : Scene P Q f L J) (i : ℕ) :
    ∃ b : ℕ → K, ∀ p ≤ 10, Probe (P^2) (y K^p*Q) (f^4) 80 512 i (b p) := by
  have hm : (border (P^2)).Monic := by rw [top_power h.toFace]; exact h.monic.pow 4
  have hd : (border (P^2)).natDegree = 80 := by
    rw [top_power h.toFace,natDegree_pow,h.degree]
  obtain ⟨B,V,Z,hB,hb,hv,hP⟩ := prepare hm hd (by decide) (by decide : 0 < 512)
  have hb' : border B = f^4 := hb.trans (top_power h.toFace)
  have hp (p : ℕ) : ∃ v : K, Probe (P^2) (y K^p*Q) (f^4) 80 512 i v := by
    obtain ⟨R,H,T,hR,hQ⟩ := prepare_num hB hv (by decide) (y K^p*Q) 512
    exact ⟨_,B,R,⟨hB,hR,V,H,Z,T,⟨0,1,by simp [hv]⟩,hP,hQ⟩,hb',rfl⟩
  choose b hb using hp
  exact ⟨b,fun p _ => hb p⟩

end J2.FourHundred.QuarticOrbit
