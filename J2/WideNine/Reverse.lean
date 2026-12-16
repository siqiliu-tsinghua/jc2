module

public import J2.WideNine.Signal
public import J2.Poles.SmallSector

/-! # The double and distinct roots of the reverse quadratic -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R T U V W H : Plane K}
    {f g D : K[X]} {a b α β z J J' : K} {m n e i j : ℕ}
open TwoFiftyFive.Nine (probe probe_parity probe_bound)
open Cluster (focus)

open scoped Classical

theorem depth_square (hv : Level (dir 1 1) P (30*e)) (hp : Level (dir 2 1) P (30*e)) :
    Depth P e (X^2) := by
  intro t ht
  rw [order_pow X_ne_zero] at ht ⊢
  have he : t = 0 := by
    by_contra hn
    rw [rootMultiplicity_eq_zero (by simpa [IsRoot] using hn),mul_zero] at ht
    omega
  subst t
  have hh := (Residue.tilt (γ:=1) (u:=1) (b:=2) (a:=1) hv hp rfl).1
  rw [show (X : K[X]).rootMultiplicity 0 = 1 by rw [← sub_zero X,← C_0,rootMultiplicity_X_sub_C,ite_eq_left rfl],mul_one,show 15*e*2 = 30*e by omega]
  simpa only [invert,TwoHundred.Seven.reverse,Nat.cast_one,one_mul,mul_one,center,
    map_zero,add_zero,subst_id,AlgHom.id_apply] using hh

theorem depth_distinct {u : K} (hu : u ≠ 0)
    (hb : ∀ t : K, t = 0 ∨ t = u →
      Bound (inward 1 1) (center t (invert 1 (30*e) P)) (-↑(15*e:ℕ))) :
    Depth P e (X*(X-C u)) := by
  intro t ht
  have ho : (X*(X-C u)).rootMultiplicity t = (if t=0 then 1 else 0)+(if t=u then 1 else 0) := by
    rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)),rootMultiplicity_X_sub_C]
    conv_lhs => lhs; rw [← sub_zero X,← C_0,rootMultiplicity_X_sub_C]
  have he : t = 0 ∨ t = u := by
    by_contra! hn
    simp [ho,hn.1,hn.2] at ht
  have hx : (X*(X-C u)).rootMultiplicity t = 1 := by
    rcases he with rfl|rfl <;> simp [ho,hu,hu.symm]
  rw [hx,mul_one]
  simpa only [invert,TwoHundred.Seven.reverse,Nat.cast_one,mul_one] using hb t he

variable [CharZero K] [IsAlgClosed K]

theorem SplitPair.sharp (h : SplitPair P Q α β a J f)
    (g : Data 2 3 15 2 30 1 P Q R D J') (ho : D.rootMultiplicity 0 = 25)
    (hz : z ≠ b) (ht : (border (invert 1 60 P)).rootMultiplicity z = 30)
    (hb : (border (invert 1 60 P)).rootMultiplicity b = 30) :
    Bound (inward 1 1) (center z (invert 1 60 P)) (-30) ∧
    Bound (inward 1 1) (center z (invert 1 90 Q)) (-45) := by
  obtain ⟨u,k,hw⟩ := h.pole g ho b
  have hm : (border (invert 1 60 P)).Monic := (g.table.monic.invert g.table.first).border_monic
  have hd : (border (invert 1 60 P)).natDegree = 60 := (g.table.monic.invert g.table.first).border_degree
  have hu : u ≠ b := by
    rintro rfl
    have hk := hw.order.symm.trans hb
    exact hw.exclude_equal (by decide) (by rw [hk]; decide) (by simp)
  have he : z = u := by
    by_contra hn
    have hl := three_orders hm.ne_zero hn hz hu
    rw [ht,hw.order,hb,hd] at hl
    have := hw.pos
    omega
  subst u
  have hk := hw.order.symm.trans ht
  subst k
  have hp := hw.sharp (by decide) (by decide)
  have hs : Source (invert 1 60 P) (invert 1 90 Q) 30 45 (-1) :=
    g.table.source g.source (by decide) rfl rfl
  exact ⟨hp,(hs.centered z).companion (row_center_starts hm.ne_zero ht)
    (by decide) (by decide) (by decide) hp⟩

theorem SplitPair.finish (h : SplitPair P Q α β a J f)
    (g : Data 2 3 15 2 30 1 P Q R D J') (ho : D.rootMultiplicity 0 = 25)
    (hs : Data.DoubleSide P 60 30 z) : False := by
  rcases hs with ⟨_,hp⟩ | ⟨hz,h₀,hz'⟩
  · obtain ⟨hg,hr⟩ := g.outer_orders (by decide) (by decide) (by decide) (z := 0)
      (by rw [ho]; decide) (by rw [ho]; decide)
    have hn : Q ≠ 0 := by
      intro he
      exact (pow_ne_zero _ g.monic.ne_zero) (by rw [← g.second,he,map_zero])
    have hq := hg.double (by decide) hr.vertex hn (p := 2) (by decide) le_rfl hp
    exact close h g.table.first g.table.second (D := X^2) (monic_X_pow _) (natDegree_X_pow _)
      (depth_square g.table.first hp) (depth_square g.table.second hq)
  have hh : border (invert 1 60 P) = faceCol (dir 1 1) 60 P := g.table.first.border_reindex 1
  erw [← hh] at h₀ hz'
  have ht := h.sharp g ho hz hz' h₀
  have hu := h.sharp g ho hz.symm h₀ hz'
  refine close h g.table.first g.table.second (D := X*(X-C z))
    (monic_X.mul (monic_X_sub_C _)) (by rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
      natDegree_X,natDegree_X_sub_C]) (depth_distinct hz ?_) (depth_distinct hz ?_)
  · rintro t (rfl|rfl)
    · exact hu.1
    exact ht.1
  rintro t (rfl|rfl)
  · exact hu.2
  exact ht.2

end J2.WideNine
