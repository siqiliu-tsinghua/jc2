module

public import J2.Orbit360.PairFit
public import J2.Residue.Side

/-! # Returning a vanishing residue to the original polynomial axis -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



namespace Quint

def Miss (P Q : Plane K) :=
  ∃ G, (border G).eval 0 ≠ 0 ∧ Value Q (G*P^2) 10 512 18 0

theorem Miss.back (hi : 0 < i)
    (h : Miss (subst (x K) (shiftY i z) P) (subst (x K) (shiftY i z) Q)) :
    Miss P Q := by
  obtain ⟨G,hg,hv⟩ := h
  refine ⟨subst (x K) (shiftY i (-z)) G,by rwa [border_shear G hi],?_⟩
  have hh (U : Plane K) :
      subst (x K) (shiftY i (-z)) (subst (x K) (shiftY i z) U) = U := by
    rw [subst_subst,subst_x,shiftY,shiftY,map_add,map_mul,map_pow,subst_y,subst_C,
      subst_x,map_neg,neg_mul,add_assoc,neg_add_cancel,add_zero,subst_id]
  have hw := hv.shift (by decide) hi (-z)
  rwa [map_mul,map_pow,hh,hh] at hw

theorem axis [CharZero K] [IsAlgClosed K] (h : Data 3 5 12 5 12 7 P Q R f J)
    (hz : z ≠ 0) (h₀ : f.rootMultiplicity 0 = 2) (hk : f.rootMultiplicity z = 5)
    (he : z ≠ b) (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 2 ∨
      f.rootMultiplicity t = 5 ∧ t = b) : Miss P Q := by
  have ht := IntegralAxis.upper h.toFace (by decide) (by omega) (by omega) (by decide)
  obtain ⟨U,V,hv,hu,_,_,hP,hQ⟩ := ht.lower_preserving (fun A B => Miss A B → Miss P Q)
    (fun _ hi ih hh => ih (hh.back (by omega))) id (by decide : 1 ≤ 7) h.table.first
    (w := dir 0 0) (by simp [dir]) (d := 0) (e := 0)
    (by intro t _; simp [wt_dir]) (by intro t _; simp [wt_dir])
  have hc : Column U V f J := ⟨⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    hu.first,hu.second,h.jn,hu.equation⟩,hP,hQ,h₀⟩
  exact hv (hc.axis hz hk he hl)

theorem undo {m : ℕ} (h : Bound (mixed 6 1) P (↑(6*m:ℕ))) :
    Bound (inward ↑(6:ℕ) ↑(1:ℕ)) (reindex (mixed 6 1) (↑(6*m:ℕ)) 1 P)
      (-((↑(6:ℕ):ℤ)*m)) ∧
    initialCol (reindex (mixed 6 1) (↑(6*m:ℕ)) 1 P) 6 1 m = border P := by
  have hp := Cover.original_bound h 1
  rw [map_one,one_mul] at hp
  refine ⟨by rw [← Nat.cast_mul]; exact hp,?_⟩
  have hh := h.undo_cover
  rw [show ramify 1 P = P by simp [ramify,zoom]] at hh
  have hz : zoom 6 1 = scaleY ((X:K[X])^6) := by simp [zoom,scaleY]
  rw [← hz,zoom_eq hp] at hh
  rw [initialCol,← Nat.cast_mul]
  exact congrArg border (mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hh)

def AxisZero (A B : K[X]) : Prop :=
  ∃ R : K[X], R.degree < ↑(10:ℕ) ∧ R.coeff 9 = 0 ∧ B ∣ A^2-R

theorem Miss.read (hp : Bound (mixed 6 1) P ↑(36:ℕ))
    (hq : Bound (mixed 6 1) Q ↑(60:ℕ)) (hd : (border Q).natDegree = 10)
    (h : Miss (reindex (mixed 6 1) ↑(36:ℕ) 1 P) (reindex (mixed 6 1) ↑(60:ℕ) 1 Q)) :
    AxisZero (border P) (border Q) := by
  obtain ⟨G,hG,hv⟩ := h
  obtain ⟨hp',hA⟩ := undo (m := 6) hp
  obtain ⟨hq',hB⟩ := undo (m := 10) hq
  have hw : Vanishes (center (0:K) (reindex (mixed 6 1) ↑(60:ℕ) 1 Q))
      (center (0:K) (G*(reindex (mixed 6 1) ↑(36:ℕ) 1 P)^2)) 10 512 18 := by
    simpa only [Vanishes,center,map_zero,add_zero,subst_id] using hv
  have h₁ := hw.unit_leading hG (by decide) (a := 6) (b := 1) (n := 6) (by decide)
    (by decide) (by simpa only [center,map_zero,add_zero,subst_id] using hq')
    (by simpa only [center,map_zero,add_zero,subst_id] using hp')
    (by decide) (by decide) (by
      simp only [center,map_zero,add_zero,subst_id]
      rw [hB,hd])
  simpa only [center,map_zero,add_zero,subst_id,hA,hB,AxisZero] using h₁

end Quint

end J2.Orbit360
