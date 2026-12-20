module

public import J2.Sixteen380.Eleven

/-! # The sixth principal minor at order 34 exceeds its degree bound -/

@[expose] public section
noncomputable section
namespace J2.Sixteen380
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q R S H : Plane K} {f g A B l : K[X]}
    {J u v z : K} {i j : ℕ}

open Minors Hankel
variable [CharZero K] [IsAlgClosed K]

theorem ElevenPoint.at_step (h : ElevenPoint P Q f J) (hb : border R = border (P^3)) (hj : j ≤ 10)
    (hr : Read (P^3) (y K^j*Q^2) R 144 120 g)
    (hv : ∀ {i : ℕ} {v : K}, 3*i ≤ 12+j →
      Value (P^3) (y K^j*Q^2) 99 120 i v → v = if 3*i = 12+j then u*l.coeff i else 0) :
    At (12+j) (expand K 3 g) (signal u l j) := by
  have he {i : ℕ} (hi : 3*i ≤ 12+j) :
      g.coeff i = if 3*i = 12+j then u*l.coeff i else 0 :=
    hv hi (h.selected hb hr (by omega))
  have hd : X^(12+j) ∣ expand K 3 g := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [coeff_expand (by decide)]
    split
    · rw [he (by omega),ite_eq_right (by omega)]
    exact rfl
  obtain ⟨W,hW⟩ := hd
  refine ⟨W,hW,?_⟩
  have hx : W.coeff 0 = (expand K 3 g).coeff (12+j) := by
    rw [hW,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
  rw [← coeff_zero_eq_eval_zero,hx,coeff_expand (by decide),signal]
  split
  · rw [he (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      show (12+j)/3 = 4+j/3 by omega]
  rw [ite_eq_right (by omega)]

theorem ElevenPoint.sixth (h : ElevenPoint P Q f J) (hb : border R = border (P^3)) {M : ℕ → K[X]}
    (t : Minors.Table (P^3) (Q^2) R 144 120 5 M) :
    X^34 ∣ (block M (Fin.val : Fin 6 → ℕ) Fin.val).det ∧
      (block M (Fin.val : Fin 6 → ℕ) Fin.val).det.coeff 34 ≠ 0 := by
  obtain ⟨u,l,hu,h₅,h₆,hw⟩ := h.principal
  let π := (expand K 3).toRingHom
  let step (r : Fin 6) := 6+r.val
  have hh := At.det (A := π.mapMatrix (block M (Fin.val : Fin 6 → ℕ) Fin.val))
    (G := Matrix.of fun r s : Fin 6 => signal u l (r.val+s.val)) (r := step) (s := step)
    (fun r s => by
      rw [show step r+step s = 12+(r.val+s.val) by unfold step; omega]
      exact h.at_step hb (j := r.val+s.val) (by omega) (t _ (by omega)) (hw (by omega)))
  rw [show (∑ r, step r)+(∑ r, step r) = 34*3 by simp [Fin.sum_univ_succ,step],
    ← RingHom.map_det] at hh
  have hne := hh.coeff.trans_ne (det_nonzero hu h₅ h₆)
  change (expand K 3 _).coeff (34*3) ≠ 0 at hne
  refine ⟨X_pow_dvd_iff.mpr ?_,?_⟩
  · intro i hi
    have hz := (hh.smaller (show i*3 < 34*3 by omega)).coeff
    change (expand K 3 _).coeff (i*3) = 0 at hz
    rwa [coeff_expand_mul (by decide : 0 < 3)] at hz
  rwa [coeff_expand_mul (by decide : 0 < 3)] at hne

theorem Eleven.at_step (h : Eleven P Q R f J) (hj : j ≤ 10)
    (hr : Read (P^3) (y K^j*Q^2) (P^3) 144 120 g)
    (hv : ∀ {i : ℕ} {v : K}, 3*i ≤ 12+j →
      Value (P^3) (y K^j*Q^2) 99 120 i v → v = if 3*i = 12+j then u*l.coeff i else 0) :
    At (12+j) (expand K 3 g) (signal u l j) :=
  h.point.at_step rfl hj hr hv

theorem Eleven.nonzero_sixth (h : Eleven P Q R f J) {M : ℕ → K[X]}
    (t : Minors.Table (P^3) (Q^2) (P^3) 144 120 5 M) :
    (block M (Fin.val : Fin 6 → ℕ) Fin.val).det.coeff 34 ≠ 0 :=
  (h.point.sixth rfl t).2

theorem fourth (g : Routed P Q H z 3 5 60 16 60 16 4 1 4 3 11 ⟨60,4,[]⟩) : False := by
  obtain ⟨P,Q,R,f,J,h⟩ := Eleven.input g.toBranch
  have ht : Residue.Table P Q R 48 80 5 := h.table
  obtain ⟨S,hS⟩ := table (ht.monic.pow 3) (by decide) (γ := 5) (n := 160) (by decide)
    (level_pow ht.first 3) (level_pow ht.second 2)
  choose T hT using MomentOrder.moment_table hS (by decide) (by decide)
  have hn := h.nonzero_sixth (forward_table hT)
  have hs : Source (invert 5 48 P) (invert 5 80 Q) 228 380 2 :=
    ht.source h.source (by decide) rfl rfl
  have ho : Moment.Order (invert 5 48 P) (invert 5 80 Q) 228 380 2 := by
    obtain ⟨a,ha⟩ := hs
    rw [Moment.Order,ha]
    exact dvd_mul_left _ _
  have hr : Moment.Ratio (invert 5 144 (P^3)) (invert 5 160 (Q^2)) 684 760 2 := by
    have hp : invert 5 144 (P^3) = (invert 5 48 P)^3 := by
      unfold invert
      rw [← ht.first.reindex_pow]; rfl
    have hq : invert 5 160 (Q^2) = (invert 5 80 Q)^2 := by
      unfold invert
      rw [← ht.second.reindex_pow]; rfl
    rw [hp,hq]
    exact (ho.power 2).denominator (by decide : 0 < 3)
  exact hn (Minors.ceiling hS hT (by decide) (k := 85) (by decide) hr (by decide)
    (I := (Fin.val : Fin 6 → ℕ)) (J := Fin.val) (d := 5)
    (fun r => by omega) (fun s => by omega)
    (i := 34) (j := 626) (by simp [Fin.sum_univ_succ]) (by decide))

end J2.Sixteen380
