module

public import J2.Twelve400.Fork

/-! # The switched first moment at the central fourfold root -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open TwoHundred

theorem central_delay (h : Face 3 4 2 5 6 P Q f J) (hc : Central f)
    (hv : AtIndex Q (G*P^2) 24 160 2 v) : v = 0 := by
  obtain ⟨h₀,a,b,ha,hb,hab,ha',hb'⟩ := hc
  obtain ⟨u,hs,hu⟩ := hv.all_roots (r := 4) (m := 6) (xs := [0,a,b]) (c := 1)
    (by rw [map_one,one_mul,h.second]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide) (by simp [Ne.symm ha,Ne.symm hb,hab])
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> omega) (by simp [h₀,ha',hb'])
  have he (z : K) (hz : z ∈ [0,a,b]) (hn : f.rootMultiplicity z = 1) : u z = 0 := by
    have ht := hu z hz
    rw [hn,map_mul,map_pow] at ht
    exact (h.chart hn (by decide)).switched_early (by decide +kernel)
      (by decide : Nat.Coprime 3 2) rfl ht (by decide) (by decide)
  have ht := hu 0 (by simp)
  rw [h₀,map_mul,map_pow] at ht
  have hh := (h.chart h₀ (by decide)).switched_early (by decide +kernel)
    (by decide : Nat.Coprime 1 3) rfl ht (by decide) (by decide)
  simpa [he a (by simp) ha',he b (by simp) hb',hh] using hs.symm

theorem central_signal (h : Face 3 4 2 5 6 P Q f J) (hc : Central f)
    (hv : AtIndex Q (P^2) 24 160 3 0) : False := by
  obtain ⟨h₀,a,b,ha,hb,hab,ha',hb'⟩ := hc
  obtain ⟨u,hs,hu⟩ := hv.all_roots (r := 4) (m := 6) (xs := [0,a,b]) (c := 1)
    (by rw [map_one,one_mul,h.second]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide) (by simp [Ne.symm ha,Ne.symm hb,hab])
    (by intro z hz; simp at hz; rcases hz with rfl|rfl|rfl <;> omega) (by simp [h₀,ha',hb'])
  have h₁ := hu a (by simp)
  have h₂ := hu b (by simp)
  have h₃ := hu 0 (by simp)
  rw [ha',map_pow] at h₁
  rw [hb',map_pow] at h₂
  rw [h₀,map_pow] at h₃
  have va := TwoHundred.early (h.chart ha' (by decide)) h₁
  have vb := TwoHundred.early (h.chart hb' (by decide)) h₂
  simp [va,vb] at hs
  rw [hs] at h₃
  have h' := h.chart h₀ (by decide)
  exact terminal_residue h' (central_tie h') h₃

theorem Fork.central (g : Fork P Q H) (hc : Central (unitLeading (col H)))
    (hz : z ≠ 0) (hg : (border G).eval 0 = z)
    (hv : Value Q (G*P^2) 24 512 60 0) : False := by
  have t := g.tie
  obtain ⟨a,b,J,_,hb,h⟩ := normalized_child g.chart t g.cut g.split
  have hw := hv.focus_weight (j := 3) (M := 160) (by decide) t.ap t.bp
    t.second (t.first.inward_power 2) hb (a^2) rfl (by decide)
  have he : focus 9 2 (2*(3*6)) (P^2) = focus 9 2 (3*6) P^2 := by
    unfold focus
    rw [show -((↑(9:ℕ):ℤ)*↑(2*(3*6):ℕ)) = (↑(2:ℕ):ℤ)* -((↑(9:ℕ):ℤ)*↑(3*6:ℕ)) by decide,
      t.first.reindex_pow]
  rw [mul_zero,he,map_pow,← mul_pow] at hw
  apply central_signal h hc
  exact hw.discard (i := 2) (by decide) (by decide)
    (by rw [h.second]; exact h.monic.pow _) (by rw [h.second,natDegree_pow,h.degree]) hz
    (by rw [zoom_border t.ap t.bp,hg]) (fun h' => central_delay h hc h')

theorem fork_impossible (h : Chart P Q 3 4 28 7 6)
    (hv : Value P Q 18 512 33 0)
    (hz : z ≠ 0) (hg : (border G).eval 0 = z)
    (hw : Value Q (G*P^2) 24 512 60 0) : False := by
  obtain ⟨_,_,_,path,g⟩ := fork h
  rcases g.sites with hc|hp
  · obtain ⟨_,he,hu⟩ := path.switched_weight hw (by decide)
    exact g.central hc hz (by rw [he,hg]) hu
  exact g.pairs hp (hv.shifts (by decide) path)

end J2.Twelve400
