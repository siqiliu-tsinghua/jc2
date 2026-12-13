module

public import J2.TwoHundred.Split
public import J2.TwoHundred.Terminal
public import J2.TwoHundred.Division
public import J2.Poles.Five
public import J2.Poles.Angle
public import J2.Residue.AllRoots

/-! # The fourfold center and the two simple centers -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial Residue Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V R : Plane K} {f g : Polynomial K} {J w t z : K}

theorem central_tie (h : Chart P Q 3 4 2 5 4) : Tie P Q 3 4 4 1 3 := by
  obtain ⟨_,_,path,_,ht⟩ := h.forced (a := 1) (b := 3)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ht

theorem single (h : Chart P Q 3 4 2 5 1) :
    ∃ U V, Shifts 3 4 5 1 P Q U V ∧ Chart U V 3 4 2 5 1 ∧ Tie U V 3 4 1 3 2 :=
  h.forced (by decide +kernel) (by decide) (by decide)

theorem satellite (h : Chart (center z P) Q 3 4 2 5 1) :
    ∃ U, PowerContact 3 P z (3*1) 3 2 U := by
  obtain ⟨U,V,path,h',ht⟩ := single h
  exact ⟨U,path.powerContact h'.first ht.first⟩

theorem Stage.fork (s : Stage U V g) (hc : Central g) : Fork U := by
  obtain ⟨h₀,a,b,ha,hb,hab,ha',hb'⟩ := hc
  refine ⟨?_,?_,?_⟩
  · obtain ⟨α,hα,hf⟩ := s.first
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq α (by decide : 0 < 3)
    have hn : u ≠ 0 := by rintro rfl; simp [← hu] at hα
    exact ⟨C u*g,by rw [natDegree_C_mul hn,s.degree],by rw [mul_pow,← map_pow,hu,hf]⟩
  · have h := s.branch 0 4 h₀ (by decide)
    exact ⟨_,h.first,(central_tie h).first,fun hi => hi.at_center _⟩
  · obtain ⟨W,hW⟩ := satellite (s.branch a 1 ha' (by decide))
    obtain ⟨Z,hZ⟩ := satellite (s.branch b 1 hb' (by decide))
    exact ⟨a,b,W,Z,ha,hb,hab,hW,hZ⟩

theorem Stage.no_cube (s : Stage U V g) (hc : Central g)
    (path : Shifts 3 4 4 6 (center w P) (center w Q) U V)
    (h : Input P Q R f J) (hl : Level (dir 1 1) P 30)
    (ht : t ≠ 0) (hw : w ≠ 0) (htw : t ≠ w)
    (h₀ : f.rootMultiplicity 0 = 2) (h₁ : f.rootMultiplicity t = 2)
    (h₂ : f.rootMultiplicity w = 6) : False := by
  obtain ⟨_,hA⟩ := light h h₀
  obtain ⟨_,hB⟩ := light h h₁
  have hu := s.fork hc
  obtain ⟨_,_,_,hs⟩ := hu.lift h.monic h.degree h.first hl ht hw htw h₀ h₁ h₂ hA hB
    (path.powerContact s.chart.first s.tie.first)
  obtain ⟨_,hT⟩ := path.power hs
  obtain ⟨Z,hZ⟩ := hu.zoom s.chart.first s.tie.first hT
  have h' := s.branch 0 4 hc.1 (by decide)
  apply terminal_cube h' (central_tie h') (S := center 0 Z)
  simpa only [center,map_pow,map_sub,subst_x] using map_dvd (center (0:K)) hZ

theorem early (h : Chart P Q 3 4 2 5 1) (hv : Value Q (P^2) 4 160 3 z) :
    z = 0 := by
  obtain ⟨U,V,path,_,ht⟩ := single h
  have hv' := hv.power_path (by decide) path
  exact hv'.early (n := 6) (by decide) ht.ap ht.bp ht.second
    ((ht.first.pow 2).mono (by decide)) (by decide) (by decide)

theorem Stage.nonzero (s : Stage U V g) (hc : Central g)
    (hv : Vanishes V (U^2) 24 200 21) : False := by
  have h : AtIndex (upper V) (child U^2) (4*6) 160 3 0 :=
    Value.next_power hv (m := 3*6) (by decide) s.tie.ap s.tie.bp
      s.tie.first s.tie.second (by decide) (by decide)
  obtain ⟨h₀,a,b,ha,hb,hab,ha',hb'⟩ := hc
  obtain ⟨β,hβ,hf⟩ := s.second
  obtain ⟨v,hs,hv⟩ := h.all_roots (xs := [0,a,b]) hf hβ s.monic s.degree
    (by decide) (by decide) (by decide) (by simp [Ne.symm ha,Ne.symm hb,hab])
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> omega) (by simp [h₀,ha',hb'])
  have h₁ := hv a (by simp)
  have h₂ := hv b (by simp)
  have h₃ := hv 0 (by simp)
  rw [ha',map_pow] at h₁
  rw [hb',map_pow] at h₂
  rw [h₀,map_pow] at h₃
  have va := early (s.branch a 1 ha' (by decide)) h₁
  have vb := early (s.branch b 1 hb' (by decide)) h₂
  simp [va,vb] at hs
  rw [hs] at h₃
  have h' := s.branch 0 4 h₀ (by decide)
  exact terminal_residue h' (central_tie h') h₃

end J2.TwoHundred
