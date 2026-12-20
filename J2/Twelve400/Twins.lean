module

public import J2.Twelve400.Split
public import J2.Cover.Recover
public import J2.Poles.TripleLaw
public import J2.Poles.EndForm
public import J2.Cluster.Unique

/-! # Reading the two terminal triples below a sixfold root -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

private theorem terminal (g : Face 3 4 2 9 6 P Q f J) (ho : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z Q) 9 128 1 0) : False := by
  have h := g.chart ho (by decide)
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 1 4) rfl
  obtain ⟨F,hF,h₀⟩ := order_factor g.monic.ne_zero z
  rw [ho] at hF
  have form := t.endForm h' path g.first g.second (g.centered z) hF
    (d := 5) rfl (by decide) rfl
  obtain ⟨D,hD,hc,hd⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) form.da
  apply (Triple.coefficient (J := J/5) h₀ form.da form.db ?_ ?_
    form.leadA form.leadB ?_ hD hc hd).ne (by simp [g.jn]) rfl
  · intro i hi h₁ h₅ h₉
    exact form.first i hi (by omega)
  · intro i hi h₀ h₄ h₈ h₁₂
    exact form.second i hi (by omega)
  · rw [← mul_div_assoc]
    exact form.eqn

structure Twins (P Q H : Plane K) (l : K[X]) : Prop where
  chart : Chart P Q 3 4 4 5 6
  tie : Tie P Q 3 4 6 1 2
  cut : Cut 3 4 4 5 6 1 2 2 9
  split : Split P Q H 3 4 6 1 2
  orbits : Orbits (unitLeading (col H)) l 2 0
  masses : Opposite.masses l = [3]

theorem twins (h : Chart P Q 3 4 4 5 6) : ∃ H l, Twins P Q H l := by
  obtain ⟨H,l,t,u,w,_,ho,hs⟩ := unique_split h h.parent_index
    (by decide +kernel) (a := 1) (b := 2) (d := 2) (e := 9) (j := 0) (l := [3])
    (by decide +kernel) (by decide)
  exact ⟨_,_,h,t,u,w,ho,hs⟩

theorem Twins.signal (g : Twins P Q H l) (hz : z ≠ 0) (hg : (border G).eval 0 = z)
    (hv : Value P (G*Q) 18 256 4 0) : False := by
  have t := g.tie
  obtain ⟨a,b,J,ha,hb,h⟩ := normalized_child g.chart t g.cut g.split
  have hw := hv.focus_weight (j := 1) (M := 128) (by decide) t.ap t.bp
    t.first t.second ha b rfl (by decide)
  rw [mul_zero] at hw
  have hu := hw.discard (i := 0) (by decide) (by decide)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree]) hz
    (by rw [zoom_border t.ap t.bp,hg]) (by
      intro W v hv'
      have he := hv'.scale (inv_ne_zero ha) (1:K)
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul,one_mul,
        ← mul_assoc W] at he
      refine (mul_eq_zero.mp (show 1/a⁻¹*v = 0 from ?_)).resolve_left (by simp [ha])
      apply g.chart.after_split t g.cut g.split he (by decide)
      intro x m hm ho
      rw [← GD.unit_order (g.split.col_ne t.bp)] at ho
      have hx : x ≠ 0 := by
        intro e
        rw [e,g.orbits.order_zero] at ho
        omega
      rw [g.orbits.order hx] at ho
      have hh := (Opposite.masses_mem l).mpr ⟨x^2,(root_mem g.orbits.ne).mpr (by omega),ho⟩
      rw [g.masses,List.mem_singleton] at hh
      rw [hh]
      exact .inr ⟨by decide,1,4,by decide +kernel,by decide,rfl,by decide,by decide⟩)
  have hp := (t.first.focus_character (u := 1) t.bp (by decide) (by decide)).scale a
  have hq := (t.second.focus_character (u := 1) t.bp (by decide) (by decide)).scale b
  obtain ⟨w,_,ho,hw⟩ := hu.recover_one h.first h.monic h.degree (by decide)
    (by decide) (by decide) hp hq (a := 1) (by decide) (by decide) g.orbits g.masses
  exact terminal h ho hw

end J2.Twelve400
