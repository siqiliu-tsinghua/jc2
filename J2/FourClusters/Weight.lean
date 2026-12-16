module

public import J2.FourClusters.Amplitude
public import J2.Residue.FirstIndex
public import J2.GD.Positive.Normalize

/-! # Multiplication by a scalar series and by the angular variable -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


theorem prepare9 (hd : (border A).natDegree = 9) (B : Plane K) :
    ∃ U R, Piece A B U R 9 25 := by
  have hn : border A ≠ 0 := fun he => by rw [he,natDegree_zero] at hd; omega
  let c := (border A).leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have he : border (MvPolynomial.C c⁻¹*A) = GD.unitLeading (border A) := by
    rw [map_mul,border_C,mul_comm]; rfl
  obtain ⟨U,R,h,_⟩ := prepared (P := MvPolynomial.C c⁻¹*A) (by rw [he]; exact GD.unit_monic hn)
    (by rw [he,GD.unit_degree hn,hd]) (by decide : 0 < 9) (by decide : 0 < 25) B
  have hv : AtIndex (MvPolynomial.C c⁻¹*A) B 9 25 0 (entry R 0 8) := ⟨_,_,h,rfl⟩
  have ht := hv.scale hc 1
  rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul,one_mul] at ht
  obtain ⟨U',R',h',_⟩ := ht
  exact ⟨_,_,h'⟩

theorem normalize9 (hd : (border A).natDegree = 9) (h : Piece A B U R 9 25) :
    border U = GD.unitLeading (border A) := by
  have hn : border A ≠ 0 := fun he => by rw [he,natDegree_zero] at hd; omega
  have hc := leadingCoeff_ne_zero.mpr hn
  refine h.border_of_degree (by decide) (GD.unit_monic hn) ((GD.unit_degree hn).trans hd) hc ?_
  rw [GD.unitLeading,mul_left_comm,← map_mul,mul_inv_cancel₀ hc,map_one,mul_one]

theorem horizontal (h : Piece A B U R 9 N) (f : K[X]) :
    Piece A (along f * B) U (along f * R) 9 N := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  exact ⟨h.monic,((along_bound f).mul h.low).mono (by omega),V,along f*H,Z,along f*T,
    hc,hp,by linear_combination along f*hq⟩

theorem testY (h : Piece A B U R 9 N) : ∃ S, Piece A (y K*B) U S 9 N := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.data
  obtain ⟨L,_,hl⟩ := h.monic.divide (by decide) ((bound_y K (axis 1)).mul h.low)
  exact ⟨_,h.monic,hl,V,y K*H+L*V,Z,y K*T,hc,hp,by linear_combination y K*hq⟩

theorem variable_motion (b d : K) : Motion (y K) (-b) b (-d) d := by
  have ht (i : ℕ) (hi : 0 < i) : coeffX (y K) i = 0 :=
    (bound_y K (axis 0)).coeffX_zero (by simp [axis,hi])
  refine ⟨fun i hi _ _ => ht i hi,?_,?_⟩ <;>
    simp [fourth,eighth,ht,act,GD.radial]

theorem Corner.quietY [CharZero K] (h : Corner A (corrected A B p) u J)
    (ht : Piece A (y K*B) U R 9 25) : Quiet R 6 := by
  obtain ⟨a,b,c,d,ha,hb⟩ := h.motion
  have hc : Piece A (y K*corrected A B p) U R 9 25 := by
    rw [corrected,mul_sub,show y K*(x K^3*(MvPolynomial.C p*A)) =
      A*(y K*x K^3*MvPolynomial.C p) by ring]
    exact ht.sub_multiple _
  exact (transfer ha ((variable_motion b d).mul hb) hc (by decide) h.form.da).quiet

end J2.FourClusters
