module

public import J2.WideNine.Reduction
public import J2.RamifiedNine.Angle
public import J2.Residue.Select
public import J2.Residue.ScaleZero

/-! # The nonzero first moment is unchanged by a linear shear -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R T U V W H : Plane K}
    {f g D : K[X]} {a b α β z J J' : K} {m n e i j : ℕ}
open TwoFiftyFive.Nine (probe probe_parity probe_bound)
open Cluster (focus)

theorem character (h : Congruent P 2 n) (he : n ≡ m [MOD 2]) :
    Cover.Character 5 2 m P := by
  intro t ht
  rw [Cover.unity ht (by decide : 5 ≡ 1 [MOD 2]),← Cover.unity ht he]
  exact TwoForty.First.character h t ht

theorem parity (h : Bound (inward 1 2) P (-↑n)) (α : K) :
    Congruent (MvPolynomial.C α*focus 1 2 n P) 2 n := by
  apply Cover.scaled
  intro d hd
  obtain ⟨u,hu,rfl⟩ := reindex_hit (P := P) hd
  have ht := h u hu
  rw [wt_inward] at ht
  rw [idx_left,idx_right,wt_inward,Nat.ModEq]
  omega

variable [CharZero K] [IsAlgClosed K]

theorem SplitPair.probe_child (h : SplitPair P Q α β a J f)
    (hv : AtIndex (MvPolynomial.C α*focus 1 2 50 P)
      (probe z*(MvPolynomial.C β*focus 1 2 75 Q)) 50 256 5 0) : False := by
  have hq := parity (n := 75) h.secondBound β
  have hs : RamifiedNine.Pair (MvPolynomial.C α*focus 1 2 50 P)
      (MvPolynomial.C β*focus 1 2 75 Q) f a J := by
    refine ⟨h.toFace,h.nz,?_,?_,(rootMultiplicity_pos h.monic.ne_zero).mp
      (by rw [h.origin]; decide),character (parity (n := 50) h.firstBound α) (by decide),?_⟩
    · intro t ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|rfl
      · exact h.plus
      exact h.minus
    · exact fun t ht => h.light t (fun he => ht (by rw [he])) (fun he => ht (by rw [he,neg_sq]))
    rw [pow_one]
    exact character ((congruent_X K 2 1).mul hq) (by decide)
  exact hs.signal_weight (by simp [TwoFiftyFive.Nine.probe,h.nz]) (character ((probe_parity z).mul hq) (by decide)) hv

theorem SplitPair.probe_nonzero (h : SplitPair P Q α β a J f)
    (hv : Value P (probe z*Q) 50 256 16 0) : False := by
  have ha : α ≠ 0 := by
    rintro rfl
    exact (pow_ne_zero 2 h.monic.ne_zero) (by rw [← h.first,map_zero,zero_mul,map_zero])
  have hu : Bound (inward 1 2) (probe z) (-1) :=
    (bound_y K _).sub (((bound_x K _).C_mul _).mono (by decide))
  have he : reindex (inward 1 2) (-1) 1 (probe z) = probe z := by
    have hy : reindex (inward 1 2) (-1) 1 (y K) = y K := by
      simpa using reindex_xy (inward 1 2) (-1) 0 1 (1:K)
    have hx : reindex (inward 1 2) (-1) 1 (x K) = x K := by
      simpa using reindex_xy (inward 1 2) (-1) 1 0 (1:K)
    rw [TwoFiftyFive.Nine.probe,map_sub,hy,reindex_C_mul,hx]
  have hh := hv.next (by decide) (by decide : 0 < 1) (by decide : 0 < 2)
    h.firstBound (n := 76) (hu.mul h.secondBound) (j := 5) (M := 256) (by decide) (by decide)
  change AtIndex (focus 1 2 50 P) (reindex (inward 1 2) (-1+ -75) 1 (probe z*Q)) 50 256 5 0 at hh
  rw [hu.reindex_mul h.secondBound,he] at hh
  apply h.probe_child (z := z)
  rw [mul_left_comm]
  exact AtIndex.scale_zero hh ha β

theorem SplitPair.pole (h : SplitPair P Q α β a J f)
    (g : Data 2 3 15 2 30 1 P Q R D J') (ho : D.rootMultiplicity 0 = 25) (z : K) :
    ∃ t k, WeightedPole (invert 1 60 P) (y K-MvPolynomial.C z) 30 1 t k := by
  have hq : Bound (dir 1 1) Q 90 := g.table.second
  obtain ⟨U,ht⟩ := table (m := 60) (n := 91) g.table.monic (by decide) (by decide : 0 < 1)
    g.table.first ((probe_bound z).mul hq)
  have hs : entry U 16 59 ≠ 0 := by
    intro he
    have hp : (border P).rootMultiplicity 0 = 50 := by
      rw [g.first,order_pow g.monic.ne_zero,ho]
    have hv := (ht.forward 256).select_power hp (by decide) (by decide) (i := 16)
      (E := 30) (by decide) (g.source.multiple (probe z)) (by
        intro t hn _
        have hm := Cover.two_orders g.monic.ne_zero hn
        rw [ho,g.degree] at hm
        rw [g.first,order_pow g.monic.ne_zero]
        omega)
    apply h.probe_nonzero (z := z)
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hv
  have hh := ht.reverse 256
  have he : invert 1 91 (probe z*Q) = (y K-MvPolynomial.C z)*invert 1 90 Q := by
    have hy : reindex (dir 1 1) 1 1 (y K) = y K := by
      simpa using reindex_xy (dir 1 1) 1 0 1 (1:K)
    change reindex (dir 1 1) (1+90) _ _ = _
    rw [(probe_bound z).reindex_mul hq,TwoFiftyFive.Nine.probe,map_sub,reindex_C_mul,hy,
      show reindex (dir 1 1) 1 1 (x K) = 1 from reindex_x K _,mul_one]
    rfl
  rw [he] at hh
  have hn := (ht.reverse_entry (i := 16) (u := 16) (j := 59) rfl).trans_ne hs
  exact hh.weighted_pole (by decide) (by decide : 16+2*30 < 256) hn
    (g.table.source (E' := 30) (F' := 45) g.source (by decide) rfl rfl) (by decide)

end J2.WideNine
