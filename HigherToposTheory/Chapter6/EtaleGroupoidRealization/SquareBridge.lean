module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftEtale
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSpan
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SpanApex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerMate
import all HigherToposTheory.Chapter6.LTopEtaleDuality
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms

/-!
HTT 6.3.5.13 (b″), p. 625. Return from the slice model to the actual
terminal shift square, following Keima Akasaka (Hub #4060, comment 8021263839).
-/

open CategoryTheory MonoidalClosed Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open ProperGeometricMorphisms PointwiseKanExtension BicartesianDualClassification
open RelativeHomotopySequence EtaleSliceFibration
noncomputable section

private theorem returnAlongCorner
    {X Y M M' N : Type*} [Category* X] [Category* Y] [Category* M]
    [Category* M'] [Category* N]
    {i : X ⥤ M} {j : X ⥤ M'} {k : M ⥤ N} {l : M' ⥤ N}
    {g : X ⥤ Y} {r : Y ⥤ N} {c : M ⥤ M'} [c.IsEquivalence]
    (a : i ⋙ c ≅ j) (b : c ⋙ l ≅ k)
    (η : i ⋙ k ≅ g ⋙ r) (θ : j ⋙ l ≅ g ⋙ r)
    (law : ∀ x, l.map (a.hom.app x) ≫ θ.hom.app x = b.hom.app (i.obj x) ≫ η.hom.app x)
    (h : IsLeftAdjointable θ) : IsLeftAdjointable η := by
  have hθ := h
  obtain ⟨_, _, ar, aj, _⟩ := hθ
  let e := c.asEquivalence
  let ai := (e.toAdjunction.comp aj).ofNatIsoRight
    (Functor.isoWhiskerRight a.symm e.inverse ≪≫ Functor.associator i c e.inverse ≪≫
      Functor.isoWhiskerLeft i e.unitIso.symm ≪≫ i.rightUnitor)
  refine isLeftAdjointable_of_corners (A := 𝟭 X) (B := 𝟭 Y) (C := c) (D := 𝟭 N)
    ar ai (a ≪≫ j.leftUnitor.symm) (g.rightUnitor ≪≫ g.leftUnitor.symm)
    (r.rightUnitor ≪≫ r.leftUnitor.symm) (k.rightUnitor ≪≫ b.symm) θ η ?_ h
  ext x
  simp [Category.assoc, law]

variable {t₀ : Sq ⟶ Tops.{u}}

/-- The only geometric input. Quantification over presentations lets the
fixed edges be shared literally. All six fillers are prescribed. -/
private def SpanPrismEquation (E : EtaleSquareSpanTransport t₀) : Prop :=
  ∀ {x m n y z : Tops.{u} _⦋0⦌}
    {i : Edge x m} {k : Edge m z} {g : Edge x y} {r : Edge y z}
    {j : Edge x n} {l : Edge n z} {φ : Edge m n} {d d' : Edge x z}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g r d')
    (T : Edge.CompStruct i φ j) (R : Edge.CompStruct φ l k),
    P.simplex = (lTopSqDownComp t₀).simplex →
    Q.simplex = (lTopSqAcrossComp t₀).simplex →
    D.simplex = (lTopSqDownComp E.sq.t').simplex →
    A.simplex = (lTopSqAcrossComp E.sq.t').simplex →
    T.simplex = SSet.yonedaEquiv E.span.transport.τ →
    R.simplex = SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1) →
    ∀ a, (mapHomotopyCategory (edgeInverseImage l)).map ((legIso T).hom.app a) ≫
        (legIso D ≪≫ (legIso A).symm).hom.app a =
      (legIso R).hom.app ((mapHomotopyCategory (edgeInverseImage i)).obj a) ≫
        (legIso P ≪≫ (legIso Q).symm).hom.app a

-- Transport both original faces along the same labeled corner.
set_option maxHeartbeats 400000 in
private theorem returnFaces (E : EtaleSquareSpanTransport t₀) (law : SpanPrismEquation E)
    {x m y z x' n y' z' : Tops.{u} _⦋0⦌}
    {i : Edge x m} {k : Edge m z} {g : Edge x y} {r : Edge y z} {d : Edge x z}
    {j : Edge x' n} {l : Edge n z'} {g' : Edge x' y'} {r' : Edge y' z'} {d' : Edge x' z'}
    (P : Edge.CompStruct i k d) (Q : Edge.CompStruct g r d)
    (D : Edge.CompStruct j l d') (A : Edge.CompStruct g' r' d')
    (hp : P.simplex = (lTopSqDownComp t₀).simplex)
    (hq : Q.simplex = (lTopSqAcrossComp t₀).simplex)
    (hd : D.simplex = (lTopSqDownComp E.sq.t').simplex)
    (ha : A.simplex = (lTopSqAcrossComp E.sq.t').simplex)
    (hg : g'.edge = g.edge) (hr : r'.edge = r.edge)
    (hi : i.edge = SSet.yonedaEquiv (vert 0 ≫ t₀))
    (hj : j.edge = SSet.yonedaEquiv (vert 0 ≫ E.sq.t'))
    (hk : k.edge = SSet.yonedaEquiv (horiz 1 ≫ t₀))
    (hl : l.edge = SSet.yonedaEquiv (horiz 1 ≫ E.sq.t'))
    (hm : IsLeftAdjointableSquare (legIso D ≪≫ (legIso A).symm)) :
    IsLeftAdjointableSquare (legIso P ≪≫ (legIso Q).symm) := by
  have hx := g'.src_eq.symm.trans ((congrArg (Tops.δ 1) hg).trans g.src_eq)
  have hy := g'.tgt_eq.symm.trans ((congrArg (Tops.δ 0) hg).trans g.tgt_eq)
  have hz := r'.tgt_eq.symm.trans ((congrArg (Tops.δ 0) hr).trans r.tgt_eq)
  subst x' y' z'
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hr
  let σ := SSet.yonedaEquiv E.span.transport.τ
  have h₂ : Tops.δ 2 σ = i.edge := by
    unfold σ
    rw [hi, ← stdSimplex.yonedaEquiv_δ_comp, E.span.τ_δ₂]
  have h₁ : Tops.δ 1 σ = j.edge := by
    unfold σ
    rw [hj, E.sq.vert0_eq, ← stdSimplex.yonedaEquiv_δ_comp, E.span.transport.τ_δ₁]
  have h₀ : Tops.δ 0 σ = SSet.yonedaEquiv E.span.transport.φEdge := by
    unfold σ
    rw [← stdSimplex.yonedaEquiv_δ_comp, E.span.transport.τ_δ₀]
    rfl
  have hs : Tops.δ 0 (Tops.δ 2 σ) = Tops.δ 1 (Tops.δ 0 σ) :=
    ConcreteCategory.congr_hom (Tops.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)) σ
  have ht : Tops.δ 0 (Tops.δ 1 σ) = Tops.δ 0 (Tops.δ 0 σ) :=
    ConcreteCategory.congr_hom (Tops.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)) σ
  let φ : Edge m n := ⟨Tops.δ 0 σ, hs.symm.trans ((congrArg (Tops.δ 0) h₂).trans i.tgt_eq),
    ht.symm.trans ((congrArg (Tops.δ 0) h₁).trans j.tgt_eq)⟩
  let T : Edge.CompStruct i φ j := ⟨σ, h₂, rfl, h₁⟩
  let R : Edge.CompStruct φ l k :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (E.sq.prism ≫ arrowEndpoint Tops 1))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, E.sq.right_δ₂]; exact h₀.symm)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, E.sq.right_δ₀, hl])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, E.sq.right_δ₁, hk])
  have he : IsIso (HomotopyCategory.homMk φ) := by
    have aux {a b : Tops.{u} _⦋0⦌} (f : Edge a b)
        (hf : f.edge = SSet.yonedaEquiv E.span.transport.φEdge) :
        IsIso (HomotopyCategory.homMk f) := by
      have h := E.span.transport.hφ_equiv
      change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv E.span.transport.φEdge))) at h
      rw [← hf] at h
      rcases f with ⟨_, rfl, rfl⟩
      exact h
    exact aux φ h₀
  have : (mapHomotopyCategory (edgeInverseImage φ)).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences
      ((HigherToposTheory.isIso_homMk_LTop_iff φ).1 he)
  exact returnAlongCorner (legIso T) (legIso R) _ _ (law P Q D A T R hp hq hd ha rfl rfl) hm

/-- Use the two unchanged edges to align the two actual square comparisons. -/
private theorem EtaleSquareSpanTransport.returnMate (E : EtaleSquareSpanTransport t₀)
    (ht : IsPushoutSquare t₀) (law : SpanPrismEquation E) :
    IsLeftAdjointableLTopSquare t₀ :=
  returnFaces E law (lTopSqDownComp t₀) (lTopSqAcrossComp t₀)
    (lTopSqDownComp E.sq.t') (lTopSqAcrossComp E.sq.t') rfl rfl rfl rfl
    (congrArg SSet.yonedaEquiv E.sq.horiz0_eq) (congrArg SSet.yonedaEquiv E.sq.vert1_eq)
    rfl rfl rfl rfl (E.isLeftAdjointable ht)

/-- Retain the classifier identification together with the comparison needed
by the two faces of the transposed transport cell. -/
private theorem shiftSquareBridge
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : Δ[1] ⟶ Base.{u + 2})
    (he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))))
    (law : SpanPrismEquation (shiftEtaleSpanTransport X e he).choose) :
    let s := reverseShift (shiftOpSquare X e)
    IsLeftAdjointableSquare (legIso (lTopSqDownComp s) ≪≫ (legIso (lTopSqAcrossComp s)).symm) ∧
      s ≫ LTop.ι = reverseShift (C := catInfinity.{u + 1})
        (square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv) := by
  let h := shiftEtaleSpanTransport X e he
  exact ⟨h.choose.returnMate (shiftPushout X e he) law, h.choose_spec.2⟩

end
end HigherToposTheory.ShiftSection
