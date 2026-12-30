module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
HTT 6.3.5.13 (b″), p. 625. Compare the two pushout legs in the terminal
shift argument of Keima Akasaka (Hub #4060, comment 8021263839).
Both comparisons use the faces of the same double cone.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
universe u

namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms RelativeHomotopySequence
noncomputable section

private abbrev Tops := (LTop.{u} : SSet.{u + 2})

private abbrev apex (Φ : DoubleShape ⟶ Tops.{u}) :=
  Edge.mk' (SSet.yonedaEquiv (CechTruncation.apexEdge Φ))

private theorem apexEquivalence {Φ : DoubleShape ⟶ Tops.{u}}
    (h : IsEquivalenceEdge (CechTruncation.apexEdge Φ)) :
    categoricalEquivalences (edgeInverseImage (apex Φ)) :=
  (HigherToposTheory.isIso_homMk_LTop_iff (apex Φ)).1 h

/-- Read the original filler in Cat∞, oriented from the composite to the long edge. -/
private def legIso {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r') :
    mapHomotopyCategory (edgeInverseImage r) ⋙ mapHomotopyCategory (edgeInverseImage e) ≅
      mapHomotopyCategory (edgeInverseImage r') := by
  apply Iso.symm
  refine natIsoOfTwoSimplex (C₀ := catInfinity.vertexEquiv x.1)
    (C₁ := catInfinity.vertexEquiv y.1) (C₂ := catInfinity.vertexEquiv z.1)
    (SSet.yonedaEquiv.symm c.simplex.1) ?_ ?_ ?_
  all_goals
    dsimp only [edgeInverseImage]
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  · exact (congrArg Subtype.val c.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · exact (congrArg Subtype.val c.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

private def postLegIso {x y z : Tops.{u} _⦋0⦌} {r : Edge x y} {e : Edge y z} {r' : Edge x z}
    (c : Edge.CompStruct r e r') :
    mapHomotopyCategory (edgeInverseImage r ≫ edgeInverseImage e) ≅
      mapHomotopyCategory (edgeInverseImage r') :=
  eqToIso (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)) ≪≫ legIso c

variable (Φ : DoubleShape ⟶ Tops.{u})

/-- The two legs have the endpoints of the fixed apex edge. Keep the simplex
itself so the face equations for the tetrahedra can be used directly. -/
private structure ApexLeg (a : SpanIdx.{u + 2}) (r r' : Δ[1] ⟶ Tops.{u}) where
  x : Tops.{u} _⦋0⦌
  first : Edge x (Tops.δ 1 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
  last : Edge x (Tops.δ 0 (SSet.yonedaEquiv (CechTruncation.apexEdge Φ)))
  first_eq : first.edge = SSet.yonedaEquiv r
  last_eq : last.edge = SSet.yonedaEquiv r'
  face : Edge.CompStruct first (apex Φ) last
  face_eq : face.simplex = SSet.yonedaEquiv (comparisonFace (point a) ≫ Φ)

private def readApexLeg {a : SpanIdx.{u + 2}} {r r' : Δ[1] ⟶ Tops.{u}}
    (h : Triangle Φ a r r') : ApexLeg Φ a r r' := by
  let C := Tops.{u}
  let σ := SSet.yonedaEquiv (comparisonFace (point a) ≫ Φ)
  obtain ⟨h₂, h₀, h₁⟩ := h
  have d (i : Fin 3) : C.δ i σ =
      SSet.yonedaEquiv (stdSimplex.δ i ≫ comparisonFace (point a) ≫ Φ) :=
    by rw [stdSimplex.yonedaEquiv_δ_comp]
  have h0 := (d 0).trans (congrArg SSet.yonedaEquiv h₀)
  have hs : C.δ 0 (C.δ 2 σ) = C.δ 1 (C.δ 0 σ) :=
    ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)) σ
  have hl : C.δ 1 (C.δ 1 σ) = C.δ 1 (C.δ 2 σ) :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)) σ).symm
  have ht : C.δ 0 (C.δ 1 σ) = C.δ 0 (C.δ 0 σ) :=
    ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)) σ
  exact ⟨C.δ 1 (C.δ 2 σ), ⟨C.δ 2 σ, rfl, hs.trans (congrArg (C.δ 1) h0)⟩,
    ⟨C.δ 1 σ, hl, ht.trans (congrArg (C.δ 0) h0)⟩,
    (d 2).trans (congrArg SSet.yonedaEquiv h₂), (d 1).trans (congrArg SSet.yonedaEquiv h₁),
    ⟨σ, rfl, h0, rfl⟩, rfl⟩

/-- Retain both square restrictions for pasting along the common diagonal. -/
private structure ApexComparison (s t : Sq ⟶ Tops.{u}) where
  cone : DoubleShape ⟶ Tops.{u}
  source : simplicialJoinInl _ _ ≫ cone = horn20RightConeIsoSquare.hom ≫ s
  target : simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _) ≫ cone =
    horn20RightConeIsoSquare.hom ≫ t
  equiv : categoricalEquivalences (edgeInverseImage (apex cone))
  left : ApexLeg cone .left (vert 1 ≫ s) (vert 1 ≫ t)
  right : ApexLeg cone .right (horiz 1 ≫ s) (horiz 1 ≫ t)

variable {s t : Sq ⟶ Tops.{u}}

private theorem readCompared (h : Compared s t) : Nonempty (ApexComparison s t) := by
  obtain ⟨Ψ, hs, ht, he, hl, hr⟩ := h
  exact ⟨⟨Ψ, hs, ht, apexEquivalence he, readApexLeg Ψ hl, readApexLeg Ψ hr⟩⟩

/-- The vertical leg (β in the strict mate comparison). -/
private def ApexComparison.leftIso (c : ApexComparison s t) :
    mapHomotopyCategory (edgeInverseImage c.left.first ≫ edgeInverseImage (apex c.cone)) ≅
      mapHomotopyCategory (edgeInverseImage c.left.last) :=
  postLegIso c.left.face

/-- The horizontal leg (α in the strict mate comparison). -/
private def ApexComparison.rightIso (c : ApexComparison s t) :
    mapHomotopyCategory (edgeInverseImage c.right.first ≫ edgeInverseImage (apex c.cone)) ≅
      mapHomotopyCategory (edgeInverseImage c.right.last) :=
  postLegIso c.right.face

/-- Apply the decoder to arbitrary pushouts with the same two incoming edges. -/
private theorem compareApexLegs (hs : IsPushoutSquare s) (ht : IsPushoutSquare t)
    (hf : horiz 0 ≫ s = horiz 0 ≫ t) (hi : vert 0 ≫ s = vert 0 ≫ t) :
    Nonempty (ApexComparison s t) := by
  let : Tops.{u}.Quasicategory := quasicategory_LTop
  exact readCompared (comparePushouts hs ht hf hi)

end
end HigherToposTheory.ShiftSection
