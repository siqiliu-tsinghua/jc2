module

public import J2.FiveQuad.Prefix
public import J2.FourAngle.Moments
public import J2.Poles.Face

/-! # Passing the three tests to a single actual octic terminal angle -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles LightJet

variable {K : Type*} [Field K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ} {p q : K}

def Vanish (P Q G : Plane K) (z : K) (i : ℕ) :=
  Vanishes (center z P) (center z (G*Q)) 8 128 i

def Tests (P Q : Plane K) (z a b : K) : Prop :=
  ∀ p q : K, Vanish P Q (ten z p q a b) z 21 ∧
    Vanish P Q (sixteen z p q a b) z 24 ∧ Vanish P Q (last z p q a b) z 27

theorem read (h : Tie U V 2 3 4 3 1) (hd : (initialCol U 3 1 8).natDegree = 8)
    (hg : image z p q T G l A) (hi : i = 15+l) (hl : l ≤ 12)
    (hv : Vanishes U (subst (x K) (translate p q T) (center z G)*V) 8 128 i) :
    FourAngle.Silent (initialCol U 3 1 8) (A*initialCol V 3 1 12) := by
  obtain ⟨W,hw,hb⟩ := hg
  have hq : zoom 3 1 (subst (x K) (translate p q T) (center z G)*V) =
      x K^(l+36)*(W*Cluster.focus 3 1 12 V) := by
    have ht := zoom_eq (show Bound (inward 3 1) V (-(↑(36:ℕ):ℤ)) from h.second)
    rw [map_mul,ht,show zoom 3 1 (subst (x K) (translate p q T) (center z G)) =
      x K^l*W from hw,pow_add]
    change x K^l*W*(x K^36*Cluster.focus 3 1 12 V) = _
    ring
  have hh := Value.zoom_to hv (by decide) h.ap h.bp h.first hq (j := 0) (M := 1)
    (by omega) (by omega)
  obtain ⟨D,hD,he,hv'⟩ := hh.read_zero (by decide) (by decide) hd
  rw [zero_mul] at he
  rw [map_mul,hb] at hv'
  exact FourAngle.silent hD he hv'

theorem exclude [CharZero K] [IsAlgClosed K] (h : Face 2 3 13 8 26 P Q f J)
    (hz : f.rootMultiplicity z = 4) (hn : z ≠ 0) (hs : Tests P Q z a b) : False := by
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (a := 3) (b := 1) (by decide) rfl
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hf := t.endForm g path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨p,q,T,hc⟩ := carry path
  have move {G : Plane K} {i : ℕ} (hv : Vanish P Q G z i) :
      Vanishes U (subst (x K) (translate p q T) (center z G)*V) 8 128 i := by
    unfold Vanish Vanishes at hv
    rw [map_mul] at hv
    simpa [spectral,Vanishes] using hc (E := 26) (d := 0) (m := 8) (N := 128) (i := i)
      (v := 0) (G := center z G) (by decide) (by simpa [spectral] using hv)
  obtain ⟨ht,hu,hv⟩ := hs p q
  let s := (border T).eval 0
  let L := front z a b s
  let M := front z b a s
  have hd : L.natDegree = 1 := front_degree hn _ _ _
  have he : M.natDegree = 1 := front_degree hn _ _ _
  have hl : image z p q T (fifth z p q a b) 3 L := fifth_image ..
  have hm : image z p q T (fifth z p q b a) 3 M := fifth_image ..
  have hi := line_image z p q a T
  have hj := line_image z p q b T
  have h₀ := hl.mul hm
  have h₁ := read t hf.da h₀ rfl (by decide) (move ht)
  have h₂ := read t hf.da (h₀.mul (hl.mul hi)) rfl (by decide) (move hu)
  have h₃ := read t hf.da ((h₀.mul h₀).mul (hi.mul hj)) rfl (by decide) (move hv)
  refine FourAngle.three hf (by simpa using h.jn) ?_ hd h₁ ?_ ?_
  · rw [natDegree_mul (by intro h; simp [h] at hd) (by intro h; simp [h] at he),hd,he]
  · apply FourAngle.Silent.scalar (a := z) _ hn
    convert h₂ using 1
    ring
  · apply FourAngle.Silent.scalar (a := z*z) _ (mul_ne_zero hn hn)
    rw [map_mul]
    convert h₃ using 1
    ring

end J2.FiveQuad
