module

public import J2.TwoFiftyTwo.Twenty.Local

/-! # The coefficient of order thirteen in the linear moment -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue Poles Cluster Opposite GD

variable {K : Type*} [Field K] {P Q R H : Plane K} {z b J : K}
  {f L : Polynomial K} {a v w : K}

theorem Stage.even (h : Stage P Q z b f) (hv : Value P Q 40 128 13 v) :
    AtIndex (left P) (right Q) (2*20) 32 4 0 := by
  obtain ⟨B,T,hT,he,_⟩ := hv
  have hw := hT.zoom (by decide) he h.tie.ap h.tie.bp h.tie.first
    (l := 60+32) (by decide)
  have hx : zoom 1 2 Q = x K^60*right Q := zoom_eq (m := 60) h.tie.second
  rw [hx] at hw
  obtain ⟨S,hw',hs⟩ := hw.unpad (n := 60) (N := 32)
  refine ⟨_,_,hw',?_⟩
  rw [← entry_pad S 4 (2*20-1) 60,← hs]
  exact entry_zoom_zero _ (by decide) (by decide)

theorem Stage.weighted (h : Stage P Q z b f) (hw : Value P (y K*Q) 40 128 13 w) :
    AtIndex (left P) (y K*right Q) (2*20) 32 4 w := by
  obtain ⟨B,T,hT,he,ht⟩ := hw
  have hv := hT.zoom (by decide) he h.tie.ap h.tie.bp h.tie.first
    (l := 61+32) (by decide)
  have hx : zoom 1 2 Q = x K^60*right Q := zoom_eq (m := 60) h.tie.second
  have hy : zoom 1 2 (y K) = x K*y K := by simp [zoom]
  rw [map_mul,hx,hy,show x K*y K*(x K^60*right Q) = x K^61*(y K*right Q) by ring] at hv
  obtain ⟨S,hv',hs⟩ := hv.unpad
  refine ⟨_,_,hv',?_⟩
  rw [← entry_pad S 4 (2*20-1) 61,← hs]
  exact (entry_zoom 1 (by decide : 0 < 2) T 13 39).trans ht

theorem monic_left (g : Input P Q R z J) : MonicY P 48 :=
  ⟨g.table.first.axis_of_level (by decide : 0 < (4:ℤ)),
    Double.monic_slice (γ := 4) (n := 2) (m := 24) (P := P) (by rw [Level,dir_one]; exact g.table.first)
      g.first g.monic g.degree⟩

variable [CharZero K] [IsAlgClosed K] {T G : Plane K}

theorem isolate (g : Input P Q R z J) (hz : z ≠ 0)
    (h : Piece P (G*Q) P T 48 128) :
    Value P (G*Q) 40 128 13 (entry T 13 47) := by
  have he : border P = C (1:K)*((X-C 0)^40*(X-C (-z))^8) := by
    rw [g.first,map_one,one_mul,map_zero,sub_zero,map_neg,sub_neg_eq_add,mul_pow,← pow_mul,← pow_mul]
  have hv : AtIndex P (G*Q) (40+8) 128 13 (entry T 13 47) := ⟨P,T,h,rfl⟩
  have hj : PowerSource P (G*Q) 24 36 2 := ⟨Q,36,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,g.source⟩
  have hh := hv.only (by decide) (by decide) (by decide) one_ne_zero
    (Ne.symm (neg_ne_zero.mpr hz)) he hj (by decide) (by decide)
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rwa [hc,AlgHom.id_apply,AlgHom.id_apply] at hh

theorem moment (g : Input P Q R z J) (hz : z ≠ 0)
    (h : Piece P (y K*Q) P T 48 128) : entry T 13 47 ≠ 0 := by
  obtain ⟨b,f,hs⟩ := stage_face g.toFace hz
  have hh := isolate (G := 1) (T := R) g hz (by rw [one_mul]; exact g.table.forward _)
  rw [one_mul] at hh
  exact hs.distinguish hz (hs.even hh) (hs.weighted (isolate g hz h))

end J2.TwoFiftyTwo.Twenty
