module

public import J2.Seven360.Pair
public import J2.Seven360.Three
public import J2.RationalMinors.Crossing

/-! # The centered crossing of width twenty-four -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Minors Hankel
variable {L' : ℕ → K[X]}

theorem single (h : Sites b P Q f J {z} M) (hn : 2*b+52 ≤ n)
    (t : Minors.Table P Q T (2*b) n 1 L') :
    X^9 ∣ (principal L' 2).det ∧ (principal L' 2).det.coeff 9 ≠ 0 := by
  obtain ⟨Z,c⟩ := h.clear
  let W : Fin 2 → K[X] := fun r => (X-C z)^r.val
  have hW (r : Fin 2) : (W r).natDegree ≤ 1 := by
    rw [show W r = _ from rfl,natDegree_pow,natDegree_X_sub_C]; omega
  obtain ⟨A,ha,d,hd⟩ := t.change_scale (Equiv.refl _) W hW
  let π := (expand K 2).toRingHom
  let G : Matrix (Fin 2) (Fin 2) K := .of fun r u => ray Z z 1 (r.val+u.val)
  have hg : G.det ≠ 0 := by
    obtain ⟨h₀,h₂,_⟩ := c.angular h (z := z) (by simp) one_ne_zero
    rw [Matrix.det_fin_two]
    change ray Z z 1 0 * ray Z z 1 2 - ray Z z 1 1 * ray Z z 1 1 ≠ 0
    rw [show ray Z z 1 1 = 0 by simp [ray],zero_mul,sub_zero]
    exact mul_ne_zero h₀ h₂
  have hw (r u : Fin 2) : At (8+r.val+u.val) (π.mapMatrix A r u) (G r u) := by
    have ht := ha r u
    rw [← map_mul] at ht
    have hv := c.edge h (k := 6) (by simp) hn (z := z) (by simp) ht
      (by omega : r.val+u.val ≤ 6) (by simp [nodes,W,pow_add])
    rw [nodes_derivative (by simp),show nodes (({z} : Finset K).erase z) = 1 by simp [nodes],
      eval_one,← add_assoc] at hv
    exact hv
  have H := At.det (r := fun r => 8+r.val) (s := Fin.val) hw
  have hs : (∑ r : Fin 2, (8+r.val))+(∑ u : Fin 2, u.val) = 9*2 := by decide
  rw [hs,← RingHom.map_det] at H
  exact transfer (i := 9) H hg hd

theorem track117 (g : Routed P Q H z 2 3 96 24 92 24 4 1 4 3 7 ⟨92,4,[]⟩) : False := by
  obtain ⟨U,V,j,T,L,hf,t,_,hc,_⟩ :=
    RationalMinors.crossing_keep (W := fun _ _ => True) g.toBranch g.centered rfl
      (by decide) (e := 4) rfl (by decide : 0 < 100) 7 (fun _ _ => trivial)
  have p := pattern g.toBranch (by omega) rfl
  obtain ⟨M,h,hz⟩ := p.collect hf (by decide)
  generalize hs : group (GD.unitLeading (col H)) 7 = s at h hz
  have h₀ := Finset.card_pos.mpr ⟨_,hz⟩
  have h₁ := h.width
  rcases show s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega with ha|ha|ha
  · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp ha
    obtain ⟨hd,hn⟩ := single h (by decide : 2*24+52 ≤ 100)
      (show Minors.Table U V T 48 100 1 L from fun i hi => t i (by omega))
    exact hn (hc (n := 15) (by decide) (by decide) (by decide) (by decide) (by decide) hd)
  · obtain ⟨w,y,hw,rfl⟩ := Finset.card_eq_two.mp ha
    obtain ⟨hd,hn⟩ := twin h hw (by decide) t
    exact hn (hc (n := 244) (by decide) (by decide) (by decide) (by decide) (by decide) hd)
  exact three g (by rwa [hs])

end J2.Seven360
