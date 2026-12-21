module

public import J2.TwentyFour396.Arc
import J2.Poles.FourCases
import J2.Poles.NestedSplit

/-! # Three possible behaviours of the smaller polynomial at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H : Plane K} {f L : K[X]} {J β : K}

inductive Far (P : Plane K) : Prop where
  | cubic (hp : Bound (dir 3 1) P 81)
  | double (z : K) (nz : z ≠ 0) (hp : Bound (dir 2 1) P 81)
      (hq : Bound (inward 1 1) (center z (reindex (dir 2 1) 81 1 P)) (-27))
  | single (z c : K) (nz : z ≠ 0) (hp : Bound (dir 1 (-1)) (center c (slide z P)) 27)

variable [CharZero K] [IsAlgClosed K]

private theorem advance (h : Poles.Sector P 81 27) (hp : Level (dir 2 1) P 81)
    (hf : MonoRow (dir 2 1) P 81) : Level (dir 3 1) P 81 := by
  have hh := (hf.top (dir 3 1)).bound
  rw [wt_idx,Nat.cast_zero,zero_mul,zero_add] at hh
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,d,hd,hlt⟩ := hp.next hh hn
  let v := blend (dir 2 1) (dir 3 1) u t
  have hx : v 0 = 2*u+3*t := by simp [v,blend]; ring
  have hy : v 1 = u+t := by simp [v,blend]
  rw [show u*(↑(81:ℕ)*dir 2 1 1)+t*(↑(81:ℕ)*dir 3 1 1) =
      ↑(81:ℕ)*v 1 by rw [hy]; simp; ring] at hb hd
  change Level v P 81 at hb
  have hgap : Gaps 4 (faceCol v (↑(81:ℕ)*v 1) P) :=
    between (p := 2) (by omega) (by omega) (by norm_num; omega) (by decide)
  have ht' := top_of_mem hb h.vertex (by simp [wt_idx])
  have hn' := ht'.faceCol_ne (by omega : v 0 ≠ 0)
  have hdeg := hb.faceCol_degree h.vertex (by omega) (by omega)
  have hz : (faceCol v (↑(81:ℕ)*v 1) P).rootMultiplicity 0 = 81 := by
    apply le_antisymm ((order_le_degree _ _).trans_eq hdeg)
    by_contra! hz
    obtain ⟨a,_,ha,ha'⟩ := hgap.order_at_zero hn' (hz.trans_eq hdeg.symm)
    have := Nat.le_of_dvd ha (h.orders (by omega) (by omega) (by omega) ht' a)
    omega
  have hmono := zero_mono hb h.vertex (by omega : 0 < v 0) (by omega) hz
  rw [hmono.eq hd,wt_idx,Nat.cast_zero,zero_mul,zero_add] at hlt
  exact lt_irrefl _ hlt

theorem Exterior.far108 (h : Exterior P Q f J) (hp : Level (dir 2 1) P 81) : Far P := by
  rcases h.sector.outer.endpoint (k := 2) (by decide) rfl hp with h₁|h₁
  · exact .cubic (advance h.sector hp
      (zero_mono hp h.sector.vertex (by decide) (by decide) h₁))
  have ht := top_of_mem hp h.sector.vertex (by simp [wt_idx])
  have hd := hp.faceCol_degree h.sector.vertex (by decide) (by decide)
  have hg : Gaps 2 (faceCol (dir 2 1) (↑(81:ℕ)*dir 2 1 1) P) :=
    faceCol_gaps (by decide) (by decide) _ _
  obtain ⟨z,hz,hu,hh⟩ := hg.order_at_zero (ht.faceCol_ne (by decide)) (by
    rw [hd]; exact lt_of_eq_of_lt h₁ (by decide))
  have := Nat.le_of_dvd hu (h.sector.orders (by decide) (by decide) (by decide) ht z)
  change (faceCol (dir 2 1) (↑(81:ℕ)*dir 2 1 1) P).rootMultiplicity 0 = 27 at h₁
  exact .double z hz hp (h.half hp (show
    (faceCol (dir 2 1) (↑(81:ℕ)*dir 2 1 1) P).rootMultiplicity z = 27 by omega))

theorem Stage.far (h : Stage P Q H f L J β) (hp : Box P 3) (hq : Box Q 4) :
    ∃ r : K, Bound (axis 0) (center β (slide r P)) 27 ∧
      Bound (axis 0) (center β (slide r Q)) 36 ∧ Far (center β (slide r P)) := by
  obtain ⟨r,m,hm,hb⟩ := h.backward hp hq
  have g := h.exterior hp hq r
  have he : Bound (dir 1 1) (slide r Q) 108 := far_slide hq.far r
  refine ⟨r,?_⟩
  rcases hm with rfl|rfl
  · have hq' := center_bound (hb.edge72 he) (by decide) β
    obtain ⟨z,hz,ho⟩ := g.smaller72 (hb.order72 he β)
    obtain ⟨c,hc⟩ := g.diagonal ho
    exact ⟨g.transfer (by decide) (by decide) (by decide) hq',hq',.single z c hz hc⟩
  have hh := hb.edge108 he (swapped (h.toFace.shear r (i := 1) (by decide)) h.site).2
  have hq' := center_bound hh (by decide) β
  have hp' : Bound (dir 2 1) (center β (slide r P)) 81 :=
    g.transfer (by decide) (by decide) (by decide) hq'
  have ha := g.sector.cap hp'
  have hq'' := g.outward.1.upper.right (by decide) (by decide) g.sector.vertex (by decide)
    ha (Bound.axis_of_level (m := 81) g.p (by decide))
  exact ⟨ha,hq'',g.far108 hp'⟩

end J2.TwentyFour396
