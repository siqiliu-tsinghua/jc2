module

public import J2.ThreeSeventyNine.Stage
public import J2.TwoFiftyTwo.SevenPair.Options
public import J2.Residue.SwitchedDelay
public import J2.MomentOrder.Group
public import J2.Residue.ScaleZero
public import J2.TwoFiftyTwo.SevenPair.Left

/-! # All three contributions are delayed through index 24 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventyNine
open Polynomial Residue Poles
open scoped Classical

open Cluster CommonRow Opposite

theorem options {a b d e j : ℕ} {l : List ℕ}
    (h : (⟨a,b,d,e,j,l⟩ : Choice) ∈ live 2 3 21 5 7 0 1 7) :
    (d=7 ∧ e=3) ∨ (a=5 ∧ b=2 ∧ d=7 ∧ e=5 ∧ ∀ m ∈ j::l, m ≤ 2) ∨
    21*((2+3)*d-e) < 90*d := by
  have ht : (live 2 3 21 5 7 0 1 7).all (fun p =>
      decide (p.d=7 ∧ p.e=3) ||
      (decide (p.a=5 ∧ p.b=2 ∧ p.d=7 ∧ p.e=5) && (p.zero::p.orders).all (· ≤ 2)) ||
      decide (21*((2+3)*p.d-p.e) < 90*p.d)) = true := by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc,
    or_assoc] using List.all_eq_true.mp ht _ h

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H L U V T : Plane K} {f F g : K[X]} {J w z v a b : K}

theorem Stage.early (h : Stage P Q R f J) (hz : f.rootMultiplicity z = 7)
    {j p : ℕ} (hj : j ≤ 25) (hp : j = 25 → 1 ≤ p)
    (hv : Value (center z P) (y K^p*center z Q) 14 256 j v) : v = 0 := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨hlt,H,s,hm⟩⟩ := (h.chart hz (by decide)).resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g g.parent_index (grid_one _) (grid_one _) t u hlt s hm
  obtain ⟨x,m,step,hx,hc⟩ := g.descend t u hlt s hm
  obtain ⟨_,n,he,hn⟩ := h.common.split hz path g t u s (w:=x)
    (by rw [hx]; exact hc.kp) (by rw [hx]; exact step.smaller)
  rcases options hl with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,cap⟩|hlt'
  · have hdiv := hn.dvd (by omega) x
    rw [GD.unit_order (s.col_ne t.bp),hx,show n=30 by omega] at hdiv
    have := hc.kp
    have := step.smaller
    omega
  · by_contra hvn
    obtain ⟨α,T,hc'⟩ := path.carry
    have hv' := hc' (G := y K^p) (by decide) hv
    rw [← pow_one V] at hv'
    let l := if j=25 then 1 else 0
    obtain ⟨i,W,hi,hw⟩ := hv'.power_child hvn (by decide) t.ap t.bp (n := 21)
      t.second t.first (l := l) (M := 128) (by
        dsimp [l]
        split
        · rename_i he'
          apply zoom_at_zero _ (by decide) (by decide)
          simp [show p ≠ 0 by have := hp he'; omega]
        · simp) (by dsimp [l]; split <;> decide)
    rw [pow_one] at hw
    have hii : i < 10 := by dsimp [l] at hi; split at hi <;> omega
    apply hvn
    refine g.after_split t u s hw (by omega) ?_
    intro w k hk hw'
    subst k
    have ht := cap _ (TwoForty.First.member (s.col_ne t.bp) ho w hk)
    rcases (show (col H).rootMultiplicity w = 1 ∨ (col H).rootMultiplicity w = 2 by omega)
      with h₁|h₂
    · rw [h₁]; exact .inl ⟨by decide,by omega⟩
    rw [h₂]
    exact .inr ⟨by decide,10,3,by decide +kernel,by decide,rfl,by omega,by decide⟩
  · have := hn.bound
    omega

open MomentOrder

theorem Stage.zero (h : Stage P Q R f J) : Value P Q 14 256 25 0 := by
  have hs : Quiet P Q 256 25 := by
    apply quiet h.table (by decide) (by decide) (h.toFace.source) (by decide)
      (E' := 252) (F' := 378) rfl rfl (by decide) (by decide)
    intro j hj
    have ht := group_bound f 7
    rw [h.degree] at ht
    refine sparse_group h.first h.monic.ne_zero (k:=7) (l:=3) (w:=if j=25 then 1 else 0)
      (by omega) (by split <;> omega) ?_
    intro t he p v hp hv
    have ht' := h.seven he
    rw [ht'] at hv
    exact h.early ht' hj (fun hq => by simpa [hq] using hp ht') hv
  have h₀ := hs.at_order h.table.monic.border_monic (z:=0) (k:=14)
    (by rw [h.first,order_pow h.monic.ne_zero,h.root]) (by decide) 0
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,pow_zero,one_mul] using h₀

theorem bottom (g : Branch P Q H z 126 2 3 21 7 7 2 7 5 2)
    {m : ℕ} (s : PositiveSide P Q L 2 3 126 105 21 21 7 6 1 m 21 5)
    (ho : Orbits (GD.unitLeading (col L)) F 1 7)
    (hl : Opposite.masses F = [7,7] ∨ Opposite.masses F = [14]) : False := by
  obtain ⟨U,V,R,J,J',a,b,h,hp,hq,ha,hf⟩ := start g s ho hl
  have hv := h.zero.next (a := 5) (b := 2) (n := 21) (by decide) (by decide) (by decide)
    hp hq (j := 10) (M := 128) (by decide) (by decide)
  exact TwoFiftyTwo.SevenPair.left g hf (G := 1) (by simp)
    (by rw [one_mul]; exact hv.scale_zero ha b)

theorem first (g : Routed P Q H z 2 3 105 21 21 7 7 2 7 5 2 ⟨105,21,[(⟨105,21,6,1,21⟩,[7, 7])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  exact bottom g.toBranch s ho (.inl hl)

theorem second (g : Routed P Q H z 2 3 105 21 21 7 7 2 7 5 2 ⟨105,21,[(⟨105,21,6,1,21⟩,[14])]⟩) : False := by
  obtain ⟨_,_,hh⟩ := g.legs
  obtain ⟨T,m,L,s,ho,hl⟩ := hh.head.orbits
  exact bottom g.toBranch s ho (.inr hl)

end J2.ThreeSeventyNine
