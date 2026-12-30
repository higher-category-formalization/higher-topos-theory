module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictTransfer
import all HigherToposTheory.Chapter6.LTopEdges
import all HigherToposTheory.Chapter6.SquareCorners
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.OpenSubsetSlices
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Span equivalence from an arbitrary étale span in `LTop` to the strict slice model

Supports HTT Theorem 6.3.5.13 Step `(b″)`, printed pp. 623–626, following Keima Akasaka
(`@Yonoha`), Hub #4060 comment 8021263839.

In `StrictTransfer.exists_strictMateComparison`, the strict slice pushout model `s : Sq ⟶ LTop`
has horizontal leg `f.inverseImage : X ⟶ Y` and vertical leg `i : X ⟶ M`, where `i ≫ t = π.inverseImage`
factors the slice pullback `π.inverseImage : X ⟶ X_{/U}` through a trivial Kan fibration
`t : M ⟶ X_{/U}`. In the actual inverse-image pushout square of the groupoid shift, however, the
étale vertical leg `b : X ⟶ Z` has an arbitrary domain ∞-topos `Z`.

This module:
1. Presents an arbitrary span `(a, b)` in `LTop` with `b` étale (`b ∈ LTop^ét`) by geometric
   morphisms `f : Y ⟶ X` and `p : Z ⟶ X` (`p.IsEtale`) without assuming any strict source equality.
2. Transports `b` through the slice classification `e : Z ≃ X_{/U}` and a section `σ : X_{/U} ⟶ M`
   of the trivial Kan fibration `t : M ⟶ X_{/U}`, obtaining an equivalence `u = e ≫ σ : Z ⟶ M`
   (`u ≫ t = e`), its `LTop` equivalence edge `φ : Z ≃ M`, and a specified 2-simplex `τ : Δ² ⟶ LTop`
   witnessing `b ≫ φ = i`.
3. Glues the constant horizontal homotopy on `a` with the square built from `τ` and `σ₀(i)` to form
   a specified span equivalence `H : Λ[2, 0] ⊗ Δ¹ ⟶ LTop` from the actual span `(a, b)` to the
   initial span of `s`.
4. Transports any square `t₀ : Sq ⟶ LTop` on the actual span `(a, b)` along `τ` to a square
   `t' : Sq ⟶ LTop` whose initial span agrees strictly with `s` (`horiz 0 ≫ s = horiz 0 ≫ t'` and
   `vert 0 ≫ s = vert 0 ≫ t'`), keeping the fourth corner and bottom leg `vert 1 ≫ t₀` fixed and
   retaining the full 2-simplex prism `P : Δ² ⟶ Fun(Δ¹, LTop)` (no fourth-corner comparison or mate
   invariance).
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleTransition
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Presenting arbitrary vertices, edges, and étale edges of `LTop` -/

private def lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : LTopStrict.{u} :=
  ⟨catInfinity.vertexEquiv v.1, isInfinityTopos_of_mem_LTop v⟩

@[simp]
private theorem lTopVertex_lTopStrictOfVertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopVertex (lTopStrictOfVertex v) = v := by
  apply Subtype.ext
  apply catInfinity.vertexEquiv.injective
  exact vertexEquiv_lTopVertex (lTopStrictOfVertex v)

private theorem lTopStrict_of_eq (X : LTopStrict.{u}) :
    LTopStrict.of X.property = X :=
  Subtype.ext (Subtype.ext rfl)

private theorem exists_geometricMorphism_of_lTopEdge {X Y : LTopStrict.{u}}
    (e : Edge (lTopVertex X) (lTopVertex Y)) :
    ∃ f : GeometricMorphism.{u, u + 1} Y.val.1 X.val.1,
      f.inverseImage = lTopEdgeFunctor e ∧
      lTopEdge (X := X) (Y := Y) (.of_geometricMorphism f) = e := by
  have hF : IsInverseImageFunctor (lTopEdgeFunctor e) := isInverseImageFunctor_lTopEdgeFunctor e
  obtain ⟨g, hg⟩ := X.property.exists_rightAdjoint Y.property hF.1
  exact ⟨⟨Y.property, X.property, g, lTopEdgeFunctor e, hg, hF.2⟩, rfl, lTopEdge_lTopEdgeFunctor e⟩

private theorem edgeInverseImage_eq_lTopEdgeFunctor_aux {X Y : LTopStrict.{u}}
    (e : Edge (lTopVertex X) (lTopVertex Y))
    (P : ∀ {A B : SSet.{u + 1}}, (A ⟶ B) → Prop) :
    P (edgeInverseImage e) ↔ P (lTopEdgeFunctor e) := by
  have hX : catInfinity.vertexEquiv (lTopVertex X).1 = X.val := vertexEquiv_lTopVertex X
  have hY : catInfinity.vertexEquiv (lTopVertex Y).1 = Y.val := vertexEquiv_lTopVertex Y
  have key (A B : SmallQuasicategory.{u + 1}) (hA : A = X.val) (hB : B = Y.val)
      (g₁ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
      (g₂ : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from X.val) Y.val)
      (hg : g₁.val = g₂.val) :
      P (catInfinity.edgeEquiv A B g₁) ↔ P (catInfinity.edgeEquiv X.val Y.val g₂) := by
    subst hA hB
    obtain rfl : g₁ = g₂ := Subtype.ext hg
    rfl
  unfold edgeInverseImage lTopEdgeFunctor
  exact key _ _ hX hY _ _ rfl

private theorem isEtale_of_mem_lTopEt {X Z : LTopStrict.{u}}
    (e : Edge (lTopVertex X) (lTopVertex Z)) (he : e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌))
    (p : GeometricMorphism.{u, u + 1} Z.val.1 X.val.1)
    (hp : p.inverseImage = lTopEdgeFunctor e) : p.IsEtale := by
  have hEt := (edge_mem_lTopEt_iff e).1 he
  have hEt' : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeFunctor e) :=
    (edgeInverseImage_eq_lTopEdgeFunctor_aux e
      (fun {A B} F ↦ IsEtaleLeftGeometricMorphism.{u, u + 1} F)).1 hEt
  rw [← hp] at hEt'
  exact (isEtaleLeftGeometricMorphism_inverseImage_iff p).1 hEt'

private theorem isIso_homMk_lTopEdge_of_categoricalEquivalence {X Y : LTopStrict.{u}}
    {u : X.val.1 ⟶ Y.val.1} (hu : IsInverseImageFunctor u)
    (huc : categoricalEquivalences u) :
    IsIso (homMk (lTopEdge (X := X) (Y := Y) hu)) := by
  rw [isIso_homMk_LTop_iff]
  refine (edgeInverseImage_eq_lTopEdgeFunctor_aux (lTopEdge (X := X) (Y := Y) hu)
    (fun {A B} F ↦ categoricalEquivalences F)).2 ?_
  rwa [lTopEdgeFunctor_lTopEdge]

private theorem homMk_lTopEdge_eq_of_areHomotopic {X Y : LTopStrict.{u}}
    {f g : X.val.1 ⟶ Y.val.1} {hf : IsInverseImageFunctor f} {hg : IsInverseImageFunctor g}
    (h : AreHomotopic f g) :
    homMk (lTopEdge (X := X) (Y := Y) hf) = homMk (lTopEdge (X := X) (Y := Y) hg) := by
  have := Y.val.2
  have := quasicategory_ihom X.val.1 Y.val.1
  have := quasicategory_inverseImageFunctors X.val.1 Y.val.1
  obtain ⟨e, he1, he0, hIso⟩ := (areHomotopic_iff_exists_equivalenceEdge f g).1 h
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at he1 he0
  change ((ihom X.val.1).obj Y.val.1).δ 1 e = functionSpaceVertexEquiv X.val.1 Y.val.1 f at he1
  change ((ihom X.val.1).obj Y.val.1).δ 0 e = functionSpaceVertexEquiv X.val.1 Y.val.1 g at he0
  obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq X.val.1 Y.val.1
  have hmem : e ∈ (inverseImageFunctors X.val.1 Y.val.1).obj (op ⦋1⦌) := by
    rw [hP]
    intro α
    have hα : α = SimplexCategory.δ (1 : Fin 2) ∨ α = SimplexCategory.δ (0 : Fin 2) := by
      have hv : α.toOrderHom 0 = 0 ∨ α.toOrderHom 0 = 1 := by
        generalize hk : α.toOrderHom 0 = k
        fin_cases k
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hv with hv | hv
      · left; ext i; fin_cases i; exact congrArg Fin.val hv
      · right; ext i; fin_cases i; exact congrArg Fin.val hv
    rcases hα with rfl | rfl
    · change P (HomotopyCategory.mk (((ihom X.val.1).obj Y.val.1).δ 1 e))
      rw [he1, ← inverseImageVertex_val hf, ← mem_fullSubcategory_obj_zero P, ← hP]
      exact (inverseImageVertex hf).2
    · change P (HomotopyCategory.mk (((ihom X.val.1).obj Y.val.1).δ 0 e))
      rw [he0, ← inverseImageVertex_val hg, ← mem_fullSubcategory_obj_zero P, ← hP]
      exact (inverseImageVertex hg).2
  let eInv : Edge (inverseImageVertex hf) (inverseImageVertex hg) :=
    Edge.mk ⟨e, hmem⟩
      (Subtype.ext (he1.trans (inverseImageVertex_val hf).symm))
      (Subtype.ext (he0.trans (inverseImageVertex_val hg).symm))
  have hIsoInv : IsIso (homMk eInv) := by
    refine SliceClassification.isIso_homMk_of_fullSubcategory_ι
      (exists_inverseImageFunctors_eq X.val.1 Y.val.1) eInv ?_
    have hmap : (eInv.map (inverseImageFunctors X.val.1 Y.val.1).ι).edge = e := rfl
    have key : ∀ {a b a' b' : ((ihom X.val.1).obj Y.val.1) _⦋0⦌}
        (k : Edge a b) (k' : Edge a' b'), k.edge = k'.edge →
        IsIso (homMk k) → IsIso (homMk k') := by
      rintro a b a' b' ⟨k, rfl, rfl⟩ ⟨k', rfl, rfl⟩ rfl hk; exact hk
    exact key (Edge.mk' e) (eInv.map (inverseImageFunctors X.val.1 Y.val.1).ι) hmap.symm hIso
  have hmemCore : eInv.edge ∈
      (equivalenceCore (inverseImageFunctors X.val.1 Y.val.1 : SSet.{u + 1})).obj (op ⦋1⦌) :=
    (edge_mem_equivalenceCore_iff_isIso_homMk eInv).2 hIsoInv
  let eCore : Edge (inverseImageCoreVertex hf) (inverseImageCoreVertex hg) :=
    Edge.mk ⟨eInv.edge, hmemCore⟩
      (Subtype.ext (eInv.src_eq.trans (inverseImageCoreVertex_val hf).symm))
      (Subtype.ext (eInv.tgt_eq.trans (inverseImageCoreVertex_val hg).symm))
  let eLift : Edge (X := (SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.val.1 Y.val.1))
      (ULift.up (inverseImageCoreVertex hf))
      (ULift.up (inverseImageCoreVertex hg)) :=
    Edge.mk (ULift.up eCore.edge) (congrArg ULift.up eCore.src_eq) (congrArg ULift.up eCore.tgt_eq)
  let eHom0 := eLift.map (lTopHomIso X Y).inv
  have hsrc : ((lTopHomIso X Y).inv.app (op ⦋0⦌) (ULift.up (inverseImageCoreVertex hf))) =
      (eHomEquiv SSet.{u + 2} (LTopStrict.hom hf)).app (op ⦋0⦌) PUnit.unit := by
    rw [LTopStrict.eHomEquiv_hom, ← lTopHomIso_lTopArrow hf]
    exact ConcreteCategory.congr_hom (congr_app (lTopHomIso X Y).hom_inv_id (op ⦋0⦌)) _
  have htgt : ((lTopHomIso X Y).inv.app (op ⦋0⦌) (ULift.up (inverseImageCoreVertex hg))) =
      (eHomEquiv SSet.{u + 2} (LTopStrict.hom hg)).app (op ⦋0⦌) PUnit.unit := by
    rw [LTopStrict.eHomEquiv_hom, ← lTopHomIso_lTopArrow hg]
    exact ConcreteCategory.congr_hom (congr_app (lTopHomIso X Y).hom_inv_id (op ⦋0⦌)) _
  have hNerve := homMk_simplicialNerveEdge_eq_of_edge (eHom0.ofEq hsrc htgt)
  exact congrArg (mapHomotopyCategory lTopNerveIso.{u}.hom).map hNerve

private theorem areHomotopic_of_comp_categoricalEquivalence_right {A B C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory] {f g : A ⟶ B} {t : B ⟶ C}
    (ht : categoricalEquivalences t) (h : AreHomotopic (f ≫ t) (g ≫ t)) :
    AreHomotopic f g := by
  obtain ⟨s, hs₁, -⟩ := (categoricalEquivalences_iff_exists_inverse t).1 ht
  rw [← areHomotopic_iff_functionSpaceIsoClass_eq] at hs₁
  have h1 : AreHomotopic (f ≫ (t ≫ s)) f := by
    simpa only [Category.comp_id] using hs₁.comp_left f
  have h2 : AreHomotopic (g ≫ (t ≫ s)) g := by
    simpa only [Category.comp_id] using hs₁.comp_left g
  have h3 : AreHomotopic (f ≫ (t ≫ s)) (g ≫ (t ≫ s)) := by
    simpa only [Category.assoc] using h.comp_right s
  exact h1.symm.trans (h3.trans h2)

/-! ### Section 2: Span equivalence cylinder and square transport from a specified triangle -/

section SpanTransport

private def spanOfLegs {C : SSet.{v}} (a b : (Δ[1] : SSet.{v}) ⟶ C)
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b) :
    SpanShape.{v} ⟶ C :=
  horn₂₀.isPushout.desc a b hab

@[reassoc]
private theorem horn20_ι₀₁_spanOfLegs {C : SSet.{v}} (a b : (Δ[1] : SSet.{v}) ⟶ C)
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b) :
    horn₂₀.ι₀₁ ≫ spanOfLegs a b hab = a :=
  horn₂₀.isPushout.inl_desc _ _ _

@[reassoc]
private theorem horn20_ι₀₂_spanOfLegs {C : SSet.{v}} (a b : (Δ[1] : SSet.{v}) ⟶ C)
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b) :
    horn₂₀.ι₀₂ ≫ spanOfLegs a b hab = b :=
  horn₂₀.isPushout.inr_desc _ _ _

private theorem span_source_eq {C : SSet.{v}} (sq : Sq.{v} ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ (horiz 0 ≫ sq) =
      stdSimplex.δ (1 : Fin 2) ≫ (vert 0 ≫ sq) := by
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [horiz, vert, stdSimplex.δ_one_eq_const, SSet.comp_const]
  · simp [horiz, vert, stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem square_initialSpan_eq {C : SSet.{v}} (sq : Sq.{v} ⟶ C) :
    simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ sq =
      spanOfLegs (horiz 0 ≫ sq) (vert 0 ≫ sq) (span_source_eq sq) := by
  have h₁ : horn₂₀.ι₀₁ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom = horiz.{v} 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  have h₂ : horn₂₀.ι₀₂ ≫ simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom = vert.{v} 0 := by
    apply (cancel_mono squareIsoNerve.hom).1
    rw [Category.assoc, Category.assoc, horn20RightConeIsoSquare_hom_inl]
    apply SSet.yonedaEquiv.injective
    apply ComposableArrows.ext₁ <;> rfl
  apply horn₂₀.isPushout.hom_ext
  · rw [horn20_ι₀₁_spanOfLegs]
    simpa only [Category.assoc] using congrArg (· ≫ sq) h₁
  · rw [horn20_ι₀₂_spanOfLegs]
    simpa only [Category.assoc] using congrArg (· ≫ sq) h₂

private theorem δ₁_comp_σ₀ :
    (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{v}) ⟶ Δ[1]) = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

private theorem δ₀_comp_σ₀ :
    (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{v}) ⟶ Δ[1]) = 𝟙 _ := by
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

private theorem δ₂_comp_σ₀ :
    (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) : (Δ[1] : SSet.{v}) ⟶ Δ[1]) =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i <;> rfl

/-- The vertical-leg transport square `Δ¹ ⊗ Δ¹ ⟶ C` obtained by gluing the specified triangle `τ`
(with `δ₂ τ = b`, `δ₀ τ = φ`, `δ₁ τ = b'`) and the degenerate triangle `σ₀ b'` along `b'`. -/
private def vertSquare {C : SSet.{v}} {b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') : Sq.{v} ⟶ C :=
  SimplicialSquareGluing.glue τ (stdSimplex.σ (0 : Fin 2) ≫ b')
    (by rw [hτ₁, ← Category.assoc, δ₁_comp_σ₀, Category.id_comp])

private theorem triangle10_vertSquare {C : SSet.{v}} {b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C) (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    SimplicialSquareGluing.triangle10 ≫ vertSquare τ hτ₁ = τ :=
  SimplicialSquareGluing.triangle10_glue ..

private theorem triangle01_vertSquare {C : SSet.{v}} {b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C) (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    SimplicialSquareGluing.triangle01 ≫ vertSquare τ hτ₁ = stdSimplex.σ (0 : Fin 2) ≫ b' :=
  SimplicialSquareGluing.triangle01_glue ..

private theorem horiz0_vertSquare {C : SSet.{v}} {b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C) (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    horiz 0 ≫ vertSquare τ hτ₁ = b := by
  change SSet.ι₀ ≫ SimplicialSquareGluing.glue _ _ _ = b
  rw [SimplicialSquareGluing.horizontal0_glue, hτ₂]

private theorem horiz1_vertSquare {C : SSet.{v}} {b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C) (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    horiz 1 ≫ vertSquare τ hτ₁ = b' := by
  change SSet.ι₁ ≫ SimplicialSquareGluing.glue _ _ _ = b'
  rw [SimplicialSquareGluing.horizontal1_glue, ← Category.assoc, δ₀_comp_σ₀, Category.id_comp]

private theorem vert0_vertSquare {C : SSet.{v}} {b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C) (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    vert 0 ≫ vertSquare τ hτ₁ =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ stdSimplex.δ (1 : Fin 2) ≫ b' := by
  change leftCylinderEndpoint 0 Δ[1] ≫ SimplicialSquareGluing.glue _ _ _ = _
  rw [SimplicialSquareGluing.vertical0_glue, ← Category.assoc, δ₂_comp_σ₀, Category.assoc]

private theorem vert1_vertSquare {C : SSet.{v}} {b' φ : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C) (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    vert 1 ≫ vertSquare τ hτ₁ = φ := by
  change leftCylinderEndpoint 1 Δ[1] ≫ SimplicialSquareGluing.glue _ _ _ = φ
  rw [SimplicialSquareGluing.vertical1_glue, hτ₀]

private theorem triangle_src_eq {C : SSet.{v}} {b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    stdSimplex.δ (1 : Fin 2) ≫ b = stdSimplex.δ (1 : Fin 2) ≫ b' := by
  rw [← hτ₂, ← hτ₁, ← Category.assoc, ← Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
  ext i; fin_cases i; rfl

-- Both restrictions are compared after transport through the same glued simplicial square.
set_option maxHeartbeats 300000 in
private theorem spanEquivalenceCylinder_overlap {C : SSet.{v}}
    {a b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    (tensorRight (Δ[1] : SSet.{v})).map (stdSimplex.δ (1 : Fin 2)) ≫
      (fst (Δ[1] : SSet.{v}) Δ[1] ≫ a) =
    (tensorRight (Δ[1] : SSet.{v})).map (stdSimplex.δ (1 : Fin 2)) ≫
      vertSquare τ hτ₁ := by
  have hfac : (tensorRight (Δ[1] : SSet.{v})).map (stdSimplex.δ (1 : Fin 2)) =
      snd (Δ[0] : SSet.{v}) Δ[1] ≫ vert 0 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [vert, stdSimplex.δ_one_eq_const, SSet.comp_const]
    · simp [vert]
  have hterm : snd (Δ[0] : SSet.{v}) Δ[1] ≫ stdSimplex.isTerminalObj₀.from Δ[1] =
      fst (Δ[0] : SSet.{v}) Δ[1] := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hL : (tensorRight (Δ[1] : SSet.{v})).map (stdSimplex.δ (1 : Fin 2)) ≫
      (fst (Δ[1] : SSet.{v}) Δ[1] ≫ a) =
      fst (Δ[0] : SSet.{v}) Δ[1] ≫ stdSimplex.δ (1 : Fin 2) ≫ a := by
    change (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{v})) ≫ fst Δ[1] Δ[1] ≫ a = _
    rw [whiskerRight_fst_assoc]
  have hR : (tensorRight (Δ[1] : SSet.{v})).map (stdSimplex.δ (1 : Fin 2)) ≫
      vertSquare τ hτ₁ =
      fst (Δ[0] : SSet.{v}) Δ[1] ≫ stdSimplex.δ (1 : Fin 2) ≫ b' := by
    rw [hfac, Category.assoc, vert0_vertSquare τ hτ₁, ← Category.assoc, hterm]
  rw [hL, hR, hab, triangle_src_eq τ hτ₂ hτ₁]

/-- The specified span equivalence cylinder `Λ[2, 0] ⊗ Δ¹ ⟶ C` transporting `(a, b)` to `(a, b')`
constantly on `a` and via `vertSquare τ` (retaining `τ`) on `b`. -/
private def spanEquivalenceCylinder {C : SSet.{v}}
    {a b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    SpanShape.{v} ⊗ (Δ[1] : SSet.{v}) ⟶ C :=
  (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{v}))).desc
    (fst (Δ[1] : SSet.{v}) Δ[1] ≫ a)
    (vertSquare τ hτ₁)
    (spanEquivalenceCylinder_overlap hab τ hτ₂ hτ₁)

private theorem spanEquivalenceCylinder_leg1 {C : SSet.{v}}
    {a b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    (horn₂₀.ι₀₁ ▷ (Δ[1] : SSet.{v})) ≫ spanEquivalenceCylinder hab τ hτ₂ hτ₁ =
      fst (Δ[1] : SSet.{v}) Δ[1] ≫ a :=
  (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{v}))).inl_desc _ _ _

private theorem spanEquivalenceCylinder_leg2 {C : SSet.{v}}
    {a b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    (horn₂₀.ι₀₂ ▷ (Δ[1] : SSet.{v})) ≫ spanEquivalenceCylinder hab τ hτ₂ hτ₁ =
      vertSquare τ hτ₁ :=
  (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{v}))).inr_desc _ _ _

private theorem ι₀_spanEquivalenceCylinder {C : SSet.{v}}
    {a b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    SSet.ι₀ ≫ spanEquivalenceCylinder hab τ hτ₂ hτ₁ = spanOfLegs a b hab := by
  apply horn₂₀.isPushout.hom_ext
  · rw [horn20_ι₀₁_spanOfLegs, ← Category.assoc,
      show horn₂₀.ι₀₁ ≫ SSet.ι₀ = horiz 0 ≫ (horn₂₀.ι₀₁ ▷ (Δ[1] : SSet.{v})) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [horiz, SSet.comp_const],
      Category.assoc, spanEquivalenceCylinder_leg1, ← Category.assoc, horiz, lift_fst,
      Category.id_comp]
  · rw [horn20_ι₀₂_spanOfLegs, ← Category.assoc,
      show horn₂₀.ι₀₂ ≫ SSet.ι₀ = horiz 0 ≫ (horn₂₀.ι₀₂ ▷ (Δ[1] : SSet.{v})) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [horiz, SSet.comp_const],
      Category.assoc, spanEquivalenceCylinder_leg2, horiz0_vertSquare τ hτ₂ hτ₁]

private theorem ι₁_spanEquivalenceCylinder {C : SSet.{v}}
    {a b b' : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') :
    SSet.ι₁ ≫ spanEquivalenceCylinder hab τ hτ₂ hτ₁ =
      spanOfLegs a b' (hab.trans (triangle_src_eq τ hτ₂ hτ₁)) := by
  apply horn₂₀.isPushout.hom_ext
  · rw [horn20_ι₀₁_spanOfLegs, ← Category.assoc,
      show horn₂₀.ι₀₁ ≫ SSet.ι₁ = horiz 1 ≫ (horn₂₀.ι₀₁ ▷ (Δ[1] : SSet.{v})) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [horiz, SSet.comp_const],
      Category.assoc, spanEquivalenceCylinder_leg1, ← Category.assoc, horiz, lift_fst,
      Category.id_comp]
  · rw [horn20_ι₀₂_spanOfLegs, ← Category.assoc,
      show horn₂₀.ι₀₂ ≫ SSet.ι₁ = horiz 1 ≫ (horn₂₀.ι₀₂ ▷ (Δ[1] : SSet.{v})) by
        apply CartesianMonoidalCategory.hom_ext <;> simp [horiz, SSet.comp_const],
      Category.assoc, spanEquivalenceCylinder_leg2, horiz1_vertSquare τ hτ₁]

private theorem isIso_homMk_const_edge {C : SSet.{v}} (x : C _⦋0⦌) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{v})) x)))) := by
  have heq : SSet.yonedaEquiv (SSet.const (X := (Δ[1] : SSet.{v})) x) = (Edge.id x).edge := by
    rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)), stdSimplex.yonedaEquiv_σ_comp,
      SSet.yonedaEquiv_const]
    rfl
  have key : ∀ {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b'),
      e.edge = e'.edge → IsIso (homMk e) → IsIso (homMk e') := by
    rintro a b a' b' ⟨e, rfl, rfl⟩ ⟨e', rfl, rfl⟩ rfl h; exact h
  exact key (Edge.id x) _ heq.symm (by rw [HomotopyCategory.homMk_id]; infer_instance)

private theorem isEquivalenceCylinder_spanEquivalenceCylinder {C : SSet.{v}} [C.Quasicategory]
    {a b b' φ : (Δ[1] : SSet.{v}) ⟶ C}
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = b)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b')
    (hφ : IsEquivalenceEdge φ) :
    IsEquivalenceCylinder (spanEquivalenceCylinder hab τ hτ₂ hτ₁) := by
  rw [isEquivalenceCylinder_iff]
  intro t
  have ht_eq (k : Fin 2) (i : (Δ[1] : SSet.{v}) ⟶ SpanShape.{v})
      (hi : i.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) = t) :
      lift (SSet.const t) (𝟙 (Δ[1] : SSet.{v})) = vert k ≫ (i ▷ (Δ[1] : SSet.{v})) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, whiskerRight_fst, ← Category.assoc, vert, lift_fst,
        SSet.const_comp, hi]
    · simp [vert]
  generalize hj : stdSimplex.obj₀Equiv t.1 = j
  fin_cases j
  · have h0 : horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; exact hj.symm
    rw [cylinderEdge, ht_eq 0 horn₂₀.ι₀₁ h0, Category.assoc, spanEquivalenceCylinder_leg1,
      ← Category.assoc, vert, lift_fst, SSet.const_comp]
    exact isIso_homMk_const_edge _
  · have h1 : horn₂₀.ι₀₁.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; exact hj.symm
    rw [cylinderEdge, ht_eq 1 horn₂₀.ι₀₁ h1, Category.assoc, spanEquivalenceCylinder_leg1,
      ← Category.assoc, vert, lift_fst, SSet.const_comp]
    exact isIso_homMk_const_edge _
  · have h2 : horn₂₀.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
      apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; exact hj.symm
    rw [cylinderEdge, ht_eq 1 horn₂₀.ι₀₂ h2, Category.assoc, spanEquivalenceCylinder_leg2,
      vert1_vertSquare τ hτ₀ hτ₁]
    exact hφ

private theorem curry_comp_arrowEndpoint {C : SSet.{v}} (s : Sq.{v} ⟶ C) (i : Fin 2) :
    curry s ≫ arrowEndpoint C i = vert i ≫ s := by
  change curry s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) C = _
  rw [comp_evalAtVertex, uncurry_curry]

private theorem δ_comp_curry_eq {C : SSet.{v}} (s : Sq.{v} ⟶ C) (j i : Fin 2)
    (hj : (stdSimplex.δ j : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i)) :
    uncurry (stdSimplex.δ j ≫ curry s) =
      lift (fst (Δ[1] : SSet.{v}) Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s := by
  rw [uncurry_natural_left, uncurry_curry, hj]
  apply congrArg (· ≫ s)
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

private theorem arrowVertex_eq_of_horiz_eq {C : SSet.{v}} {s₁ s₂ : Sq.{v} ⟶ C}
    {j₁ j₂ i₁ i₂ : Fin 2}
    (hj₁ : (stdSimplex.δ j₁ : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i₁))
    (hj₂ : (stdSimplex.δ j₂ : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i₂))
    (h : horiz i₁ ≫ s₁ = horiz i₂ ≫ s₂) :
    stdSimplex.δ j₁ ≫ curry s₁ = stdSimplex.δ j₂ ≫ curry s₂ := by
  apply uncurry_injective
  rw [δ_comp_curry_eq s₁ j₁ i₁ hj₁, δ_comp_curry_eq s₂ j₂ i₂ hj₂]
  have hfac (k : Fin 2) :
      lift (fst (Δ[1] : SSet.{v}) Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm k)) =
        fst (Δ[1] : SSet.{v}) Δ[0] ≫ horiz k := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [horiz]
    · simp [horiz, SSet.comp_const]
  rw [hfac i₁, hfac i₂, Category.assoc, Category.assoc, h]

private theorem horiz_eq_of_arrowVertex_eq {C : SSet.{v}} {s₁ s₂ : Sq.{v} ⟶ C}
    {j₁ j₂ i₁ i₂ : Fin 2}
    (hj₁ : (stdSimplex.δ j₁ : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i₁))
    (hj₂ : (stdSimplex.δ j₂ : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i₂))
    (h : stdSimplex.δ j₁ ≫ curry s₁ = stdSimplex.δ j₂ ≫ curry s₂) :
    horiz i₁ ≫ s₁ = horiz i₂ ≫ s₂ := by
  have hu := congrArg uncurry h
  rw [δ_comp_curry_eq s₁ j₁ i₁ hj₁, δ_comp_curry_eq s₂ j₂ i₂ hj₂] at hu
  let sec : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from Δ[1])
  have hsec (k : Fin 2) :
      sec ≫ lift (fst (Δ[1] : SSet.{v}) Δ[0]) (SSet.const (stdSimplex.obj₀Equiv.symm k)) =
        horiz k := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [sec, horiz]
    · simp [sec, horiz, SSet.comp_const]
  have h2 := congrArg (sec ≫ ·) hu
  simpa only [← Category.assoc, hsec] using h2

private theorem horiz_braiding (i : Fin 2) :
    horiz.{v} i ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = vert i :=
  lift_braiding_hom ..

private theorem vert_braiding (i : Fin 2) :
    vert.{v} i ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom = horiz i :=
  lift_braiding_hom ..

private theorem areHomotopic_of_triangle_in_arrow {C : SSet.{v}} [C.Quasicategory]
    {F₀ F' G : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C}
    (P : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ P = G)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ P = F₀)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ P = F')
    (hG : IsEquivalenceEdge G) :
    AreHomotopic ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ uncurry F₀)
      ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ uncurry F') := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{v}) C
  let A := (ihom (Δ[1] : SSet.{v})).obj C
  let s := SSet.yonedaEquiv P
  have hd₂ : A.δ (2 : Fin 3) s = SSet.yonedaEquiv G := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₂]
  have hd₁ : A.δ (1 : Fin 3) s = SSet.yonedaEquiv F₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁]
  have hd₀ : A.δ (0 : Fin 3) s = SSet.yonedaEquiv F' := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₀]
  let eG : Edge (A.δ 1 (SSet.yonedaEquiv G)) (A.δ 0 (SSet.yonedaEquiv G)) := Edge.mk' _
  let eF' : Edge (A.δ 0 (SSet.yonedaEquiv G)) (A.δ 0 (SSet.yonedaEquiv F')) :=
    Edge.mk (SSet.yonedaEquiv F') (by
      rw [← hd₀, ← hd₂]
      exact (ConcreteCategory.congr_hom (A.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)) s).symm) rfl
  let eF₀ : Edge (A.δ 1 (SSet.yonedaEquiv G)) (A.δ 0 (SSet.yonedaEquiv F')) :=
    Edge.mk (SSet.yonedaEquiv F₀) (by
      rw [← hd₁, ← hd₂]
      exact (ConcreteCategory.congr_hom (A.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)) s).symm) (by
      rw [← hd₁, ← hd₀]
      exact ConcreteCategory.congr_hom (A.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)) s)
  have hcomp : homMk eG ≫ homMk eF' = homMk eF₀ :=
    HomotopyCategory.homMk_comp_homMk ⟨s, hd₂, hd₀, hd₁⟩
  have hHomF : AreHomotopic F₀ F' := by
    have hEq := areHomotopic_of_homMk_comp_eq (C := A) (F := eF₀) (G := eG) (F' := eF') hG hcomp
    have h0 : SSet.yonedaEquiv.symm eF₀.edge = F₀ := Equiv.symm_apply_apply SSet.yonedaEquiv F₀
    have h1 : SSet.yonedaEquiv.symm eF'.edge = F' := Equiv.symm_apply_apply SSet.yonedaEquiv F'
    rwa [h0, h1] at hEq
  exact (areHomotopic_uncurry hHomF).comp_left (β_ (Δ[1] : SSet.{v}) Δ[1]).hom

private theorem isEquivalenceEdge_curry_vertSquare {C : SSet.{v}} [C.Quasicategory]
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b')
    (hφ : IsEquivalenceEdge φ) :
    IsEquivalenceEdge (curry (vertSquare τ hτ₁)) := by
  change IsEquivalenceCylinder (vertSquare τ hτ₁)
  rw [isEquivalenceCylinder_iff]
  intro x
  generalize hj : stdSimplex.obj₀Equiv x = j
  fin_cases j
  · have hx : x = stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective hj
    rw [hx, cylinderEdge]
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (vert 0 ≫ vertSquare τ hτ₁))))
    rw [vert0_vertSquare τ hτ₁]
    have hconst : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{v}) ≫
        stdSimplex.δ (1 : Fin 2) ≫ b' =
        SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ b')) := by
      let x₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ b')
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ b' = SSet.const x₀ := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [h1, SSet.comp_const, SSet.yonedaEquiv_const]
    rw [hconst]
    exact isIso_homMk_const_edge _
  · have hx : x = stdSimplex.obj₀Equiv.symm 1 := stdSimplex.obj₀Equiv.injective hj
    rw [hx, cylinderEdge]
    change IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (vert 1 ≫ vertSquare τ hτ₁))))
    rw [vert1_vertSquare τ hτ₀ hτ₁]
    exact hφ

/-- Data of transporting a square `t₀ : Sq ⟶ C` along a specified vertical-leg triangle `τ`
(with `δ₂ τ = vert 0 ≫ t₀`, `δ₀ τ = φ`, `δ₁ τ = b'`) to a square `t'` with initial span
`(horiz 0 ≫ t₀, b')` and unchanged bottom leg `vert 1 ≫ t₀`, retaining the full 2-simplex prism
`P : Δ² ⟶ Fun(Δ¹, C)`. -/
private structure SquareTransportData {C : SSet.{v}} (t₀ : Sq.{v} ⟶ C)
    {b' φ : (Δ[1] : SSet.{v}) ⟶ C} (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b') where
  t' : Sq.{v} ⟶ C
  prism : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C
  horiz0_eq : horiz 0 ≫ t' = horiz 0 ≫ t₀
  vert0_eq : vert 0 ≫ t' = b'
  vert1_eq : vert 1 ≫ t' = vert 1 ≫ t₀
  prism_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ prism = curry (vertSquare τ hτ₁)
  prism_δ₁ : stdSimplex.δ (1 : Fin 3) ≫ prism = curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t₀)
  prism_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ prism = curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t')
  prism_endpoint0 : prism ≫ arrowEndpoint C 0 = stdSimplex.σ (0 : Fin 2) ≫ (horiz 0 ≫ t₀)
  right_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ (prism ≫ arrowEndpoint C 1) = φ
  right_δ₁ : stdSimplex.δ (1 : Fin 3) ≫ (prism ≫ arrowEndpoint C 1) = horiz 1 ≫ t₀
  right_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ (prism ≫ arrowEndpoint C 1) = horiz 1 ≫ t'
  areHomotopic : AreHomotopic t₀ t'
  isPushout : IsPushoutSquare t₀ → IsPushoutSquare t'

-- The prism simultaneously fixes the prescribed vertical triangle and both endpoints.
set_option maxHeartbeats 400000 in
private theorem exists_transportPrism {C : SSet.{v}} [C.Quasicategory]
    (t₀ : Sq.{v} ⟶ C) {b' φ : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b')
    (hφ : IsEquivalenceEdge φ) :
    ∃ P : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C,
      stdSimplex.δ (2 : Fin 3) ≫ P = curry (vertSquare τ hτ₁) ∧
      stdSimplex.δ (1 : Fin 3) ≫ P = curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t₀) ∧
      P ≫ arrowEndpoint C 0 = stdSimplex.σ (0 : Fin 2) ≫ (horiz 0 ≫ t₀) := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{v}) C
  have := innerFibration_arrowEndpoint_zero (C := C)
  let a := horiz 0 ≫ t₀
  let G : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C := curry (vertSquare τ hτ₁)
  let F₀ : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C :=
    curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t₀)
  have hGF : stdSimplex.δ (1 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ F₀ :=
    arrowVertex_eq_of_horiz_eq stdSimplex.δ_one_eq_const stdSimplex.δ_one_eq_const (by
      rw [horiz0_vertSquare τ hτ₂ hτ₁, ← Category.assoc, horiz_braiding])
  have hG_iso : IsEquivalenceEdge G := isEquivalenceEdge_curry_vertSquare τ hτ₀ hτ₁ hφ
  have hG_cocart : LeanFormalizations.Quasicategories.IsCocartesianEdge (arrowEndpoint C 0) G :=
    isCocartesianEdge_of_invStruct (arrowEndpoint C 0) G
      ((isIso_homMk_iff_nonempty_invStruct _).1 hG_iso)
  let d : SpanShape.{v} ⟶ (ihom (Δ[1] : SSet.{v})).obj C :=
    horn₂₀.isPushout.desc G F₀ hGF
  have hsq : CommSq d (horn 2 0).ι (arrowEndpoint C 0) (stdSimplex.σ (0 : Fin 2) ≫ a) := by
    constructor
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, horn₂₀.isPushout.inl_desc, ← Category.assoc,
        show horn₂₀.ι₀₁ ≫ (horn 2 0).ι = stdSimplex.δ (2 : Fin 3) from rfl,
        ← Category.assoc, δ₂_comp_σ₀, Category.assoc, curry_comp_arrowEndpoint,
        vert0_vertSquare τ hτ₁, span_source_eq t₀, triangle_src_eq τ hτ₂ hτ₁]
    · rw [← Category.assoc, horn₂₀.isPushout.inr_desc, ← Category.assoc,
        show horn₂₀.ι₀₂ ≫ (horn 2 0).ι = stdSimplex.δ (1 : Fin 3) from rfl,
        ← Category.assoc, δ₁_comp_σ₀, Category.id_comp, curry_comp_arrowEndpoint,
        ← Category.assoc, vert_braiding]
  have hinit : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v} 0 ≫ d = G := by
    have h01 : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge.{v} 0 = horn₂₀.ι₀₁ := by
      apply (cancel_mono (horn 2 (0 : Fin 3)).ι).1
      rw [LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι, horn.ι_ι]
      apply congrArg SSet.stdSimplex.map
      ext j
      fin_cases j <;> decide
    rw [h01]
    exact horn₂₀.isPushout.inl_desc _ _ _
  obtain ⟨l⟩ :=
    ((LeanFormalizations.Quasicategories.isCocartesianEdge_iff_hasLift_firstOuterHorn
      (arrowEndpoint C 0) G).1 hG_cocart 0 hsq hinit).exists_lift
  refine ⟨l.l, ?_, ?_, l.fac_right⟩
  · rw [show stdSimplex.δ (2 : Fin 3) = horn₂₀.ι₀₁ ≫ (horn 2 0).ι from rfl,
      Category.assoc, l.fac_left]
    exact horn₂₀.isPushout.inl_desc _ _ _
  · rw [show stdSimplex.δ (1 : Fin 3) = horn₂₀.ι₀₂ ≫ (horn 2 0).ι from rfl,
      Category.assoc, l.fac_left]
    exact horn₂₀.isPushout.inr_desc _ _ _

-- The three faces reduce through the chosen prism and arrow evaluation maps.
set_option maxHeartbeats 400000 in
private def transportSquareOfPrism {C : SSet.{v}} [C.Quasicategory]
    (t₀ : Sq.{v} ⟶ C) {b' φ : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b')
    (hφ : IsEquivalenceEdge φ)
    (P : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (hP₂ : stdSimplex.δ (2 : Fin 3) ≫ P = curry (vertSquare τ hτ₁))
    (hP₁ : stdSimplex.δ (1 : Fin 3) ≫ P = curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t₀))
    (hPr : P ≫ arrowEndpoint C 0 = stdSimplex.σ (0 : Fin 2) ≫ (horiz 0 ≫ t₀)) :
    SquareTransportData t₀ (φ := φ) τ hτ₁ := by
  let F' : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C := stdSimplex.δ (0 : Fin 3) ≫ P
  let t' : Sq.{v} ⟶ C := (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ uncurry F'
  have hF' : curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t') = F' := by
    simp only [t', ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp,
      curry_uncurry]
  have hhoriz0 : horiz 0 ≫ t' = horiz 0 ≫ t₀ := by
    have h1 : horiz 0 ≫ t' = F' ≫ arrowEndpoint C 0 := by
      rw [← hF', curry_comp_arrowEndpoint, ← Category.assoc (vert 0), vert_braiding]
    rw [h1, show F' = stdSimplex.δ (0 : Fin 3) ≫ P from rfl, Category.assoc, hPr,
      ← Category.assoc, δ₀_comp_σ₀, Category.id_comp]
  have hvert0 : vert 0 ≫ t' = b' := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ F' =
        stdSimplex.δ (0 : Fin 2) ≫ curry (vertSquare τ hτ₁) := by
      rw [show F' = stdSimplex.δ (0 : Fin 3) ≫ P from rfl, ← hP₂, ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.yonedaEquiv.injective; apply SSet.stdSimplex.objEquiv.injective
      ext i; fin_cases i; rfl
    rw [← hF'] at h1
    have h2 := horiz_eq_of_arrowVertex_eq stdSimplex.δ_one_eq_const stdSimplex.δ_zero_eq_const h1
    rw [← Category.assoc, horiz_braiding, horiz1_vertSquare τ hτ₁] at h2
    exact h2
  have hvert1 : vert 1 ≫ t' = vert 1 ≫ t₀ := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ F' =
        stdSimplex.δ (0 : Fin 2) ≫ curry ((β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t₀) := by
      rw [show F' = stdSimplex.δ (0 : Fin 3) ≫ P from rfl, ← hP₁, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [← hF'] at h1
    have h2 := horiz_eq_of_arrowVertex_eq stdSimplex.δ_zero_eq_const stdSimplex.δ_zero_eq_const h1
    simpa only [← Category.assoc, horiz_braiding] using h2
  have hG_iso : IsEquivalenceEdge (curry (vertSquare τ hτ₁)) :=
    isEquivalenceEdge_curry_vertSquare τ hτ₀ hτ₁ hφ
  have hHom : AreHomotopic t₀ t' := by
    have h := areHomotopic_of_triangle_in_arrow P hP₂ hP₁ rfl hG_iso
    simpa only [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp, t'] using h
  exact
    { t' := t'
      prism := P
      horiz0_eq := hhoriz0
      vert0_eq := hvert0
      vert1_eq := hvert1
      prism_δ₂ := hP₂
      prism_δ₁ := hP₁
      prism_δ₀ := hF'.symm
      prism_endpoint0 := hPr
      right_δ₂ := by rw [← Category.assoc, hP₂, curry_comp_arrowEndpoint, vert1_vertSquare τ hτ₀ hτ₁]
      right_δ₁ := by rw [← Category.assoc, hP₁, curry_comp_arrowEndpoint, ← Category.assoc, vert_braiding]
      right_δ₀ := by
        rw [← Category.assoc]
        change F' ≫ arrowEndpoint C 1 = horiz 1 ≫ t'
        rw [← hF', curry_comp_arrowEndpoint, ← Category.assoc (vert 1), vert_braiding]
      areHomotopic := hHom
      isPushout := fun hpo ↦ (isColimitDiagram_iff_of_areHomotopic (hHom.comp_left _)).1 hpo }

private def transportSquareOfTriangle {C : SSet.{v}} [C.Quasicategory]
    (t₀ : Sq.{v} ⟶ C) {b' φ : (Δ[1] : SSet.{v}) ⟶ C}
    (τ : (Δ[2] : SSet.{v}) ⟶ C)
    (hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ = vert 0 ≫ t₀)
    (hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = φ)
    (hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ = b')
    (hφ : IsEquivalenceEdge φ) : SquareTransportData t₀ (φ := φ) τ hτ₁ :=
  let hP := exists_transportPrism t₀ τ hτ₂ hτ₀ hτ₁ hφ
  transportSquareOfPrism t₀ τ hτ₀ hτ₁ hφ hP.choose hP.choose_spec.1 hP.choose_spec.2.1
    hP.choose_spec.2.2

end SpanTransport

/-! ### Section 3: Matching an arbitrary étale span in `LTop` to the strict slice model -/

/-- Packaged output matching the initial span `(f*, p*)` (for an étale geometric morphism
`p : Z ⟶ X` with arbitrary domain topos `Z`) to the strict slice model supplied by
`StrictTransfer.exists_strictMateComparison`, via slice classification `e : Z ≃ X_{/U}` and
a section of the trivial Kan fibration `t : M ⟶ X_{/U}`, with a specified triangle `τ` and
span equivalence cylinder `H`. -/
private structure StrictSliceSpanTransport {X Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (p : GeometricMorphism.{u, u + 1} Z X) where
  U : X _⦋0⦌
  hSU : (sliceOver U).Quasicategory
  hSfU : (sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory
  π : GeometricMorphism.{u, u + 1} (sliceOver U) X
  η : AdjunctionUnitTransformation (sliceProj U) π.inverseImage
  hη : η.IsUnit
  e : Z ⟶ sliceOver U
  he : categoricalEquivalences e
  hInv : AreHomotopic (p.inverseImage ≫ e) π.inverseImage
  ρ : GeometricMorphism.{u, u + 1} (sliceOver (f.inverseImage.app (op ⦋0⦌) U)) Y
  θ : AdjunctionUnitTransformation (sliceProj (f.inverseImage.app (op ⦋0⦌) U)) ρ.inverseImage
  hθ : θ.IsUnit
  M : SSet.{u + 1}
  hM : IsInfinityTopos.{u, u + 1} M
  i : X ⟶ M
  t : M ⟶ sliceOver U
  k : M ⟶ sliceOver (f.inverseImage.app (op ⦋0⦌) U)
  hi : IsInverseImageFunctor i
  hk : IsInverseImageFunctor k
  w : f.inverseImage ≫ ρ.inverseImage = i ≫ k
  o : M _⦋0⦌
  α : Edge o (i.app (op ⦋0⦌) U)
  hmono : Mono i
  ht : trivialKanFibrations t
  hit : i ≫ t = π.inverseImage
  ho : IsFinal M o
  htα : t.app (op ⦋1⦌) α.edge = (sliceUnitSection η).edge
  hkα : k.app (op ⦋1⦌) α.edge = (sliceUnitSection θ).edge
  hpo : IsPushoutSquare (lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
    (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
    (.of_geometricMorphism ρ) hk w)
  hmate : IsLeftAdjointableSquare (p' := f.inverseImage) (q' := i) (p := k)
      (q := ρ.inverseImage) (eqToIso (strictComm w))
  hcomp : ∀ t' : Sq ⟶ (LTop.{u} : SSet.{u + 2}), IsPushoutSquare t' →
    horiz 0 ≫ lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w = horiz 0 ≫ t' →
    vert 0 ≫ lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w = vert 0 ≫ t' →
    Compared (lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w) t'
  u : Z ⟶ M
  hu : IsInverseImageFunctor u
  huc : categoricalEquivalences u
  hut : u ≫ t = e
  hpu_i : AreHomotopic (p.inverseImage ≫ u) i
  hφ_iso : IsIso (homMk (lTopEdge (X := .of p.sourceTopos) (Y := .of hM) hu))
  hφ_equiv : IsEquivalenceEdge
    (SSet.yonedaEquiv.symm (lTopEdge (X := .of p.sourceTopos) (Y := .of hM) hu).edge)
  τ : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})
  H : SpanShape.{u + 2} ⊗ (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})
  horiz_s : horiz 0 ≫ lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w =
    SSet.yonedaEquiv.symm (lTopEdge (X := .of f.targetTopos)
      (Y := .of f.sourceTopos) (.of_geometricMorphism f)).edge
  τ_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ =
    SSet.yonedaEquiv.symm (lTopEdge (X := .of p.targetTopos)
      (Y := .of p.sourceTopos) (.of_geometricMorphism p)).edge
  τ_δ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ =
    SSet.yonedaEquiv.symm (lTopEdge (X := .of p.sourceTopos) (Y := .of hM) hu).edge
  τ_δ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ =
    vert 0 ≫ lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w
  H_ι₀ : SSet.ι₀ ≫ H = spanOfLegs
    (SSet.yonedaEquiv.symm (lTopEdge (X := .of f.targetTopos)
      (Y := .of f.sourceTopos) (.of_geometricMorphism f)).edge)
    (SSet.yonedaEquiv.symm (lTopEdge (X := .of p.targetTopos)
      (Y := .of p.sourceTopos) (.of_geometricMorphism p)).edge)
    ((lTopEdge (X := .of f.targetTopos) (Y := .of f.sourceTopos)
      (.of_geometricMorphism f)).δ_one_yonedaEquiv_symm.trans
      (lTopEdge (X := .of p.targetTopos) (Y := .of p.sourceTopos)
        (.of_geometricMorphism p)).δ_one_yonedaEquiv_symm.symm)
  H_ι₁ : SSet.ι₁ ≫ H = simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫
    lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w
  H_leg1 : (horn₂₀.ι₀₁ ▷ (Δ[1] : SSet.{u + 2})) ≫ H =
    fst (Δ[1] : SSet.{u + 2}) Δ[1] ≫
      SSet.yonedaEquiv.symm (lTopEdge (X := .of f.targetTopos)
        (Y := .of f.sourceTopos) (.of_geometricMorphism f)).edge
  H_leg2 : (horn₂₀.ι₀₂ ▷ (Δ[1] : SSet.{u + 2})) ≫ H = vertSquare τ τ_δ₁
  H_tri10 : SimplicialSquareGluing.triangle10 ≫ (horn₂₀.ι₀₂ ▷ (Δ[1] : SSet.{u + 2})) ≫ H = τ
  H_equiv : IsEquivalenceCylinder H

private def StrictSliceSpanTransport.strictSquare {X Y Z : SSet.{u + 1}}
    {f : GeometricMorphism.{u, u + 1} Y X} {p : GeometricMorphism.{u, u + 1} Z X}
    (d : StrictSliceSpanTransport f p) : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2}) :=
  lTopSquare (X := .of d.π.targetTopos) (Y := .of d.ρ.targetTopos)
    (M := .of d.hM) (D := .of d.ρ.sourceTopos) (.of_geometricMorphism f) d.hi
    (.of_geometricMorphism d.ρ) d.hk d.w

private def StrictSliceSpanTransport.φEdge {X Y Z : SSet.{u + 1}}
    {f : GeometricMorphism.{u, u + 1} Y X} {p : GeometricMorphism.{u, u + 1} Z X}
    (d : StrictSliceSpanTransport f p) : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) :=
  SSet.yonedaEquiv.symm (lTopEdge (X := .of p.sourceTopos) (Y := .of d.hM) d.hu).edge

/-- Construct the strict slice span transport from any geometric morphism `f : Y ⟶ X` and any
étale geometric morphism `p : Z ⟶ X` with arbitrary domain topos `Z`. -/
private theorem exists_strictSliceSpanTransport
    {X Y Z : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} Y X)
    (p : GeometricMorphism.{u, u + 1} Z X)
    (hp : p.IsEtale) :
    Nonempty (StrictSliceSpanTransport f p) := by
  have hX := f.targetTopos
  have hY := f.sourceTopos
  have hZ := p.sourceTopos
  have := hX.quasicategory_ambient
  have := hY.quasicategory_ambient
  have := hZ.quasicategory_ambient
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  obtain ⟨U, π, e, hπ, he, hInv, -⟩ := exists_sliceEquivalence_of_isEtale p hp
  have hSU : (sliceOver U).Quasicategory := π.sourceTopos.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨ρ, hρ, -⟩ := hY.exists_geometricMorphism_slice (f.inverseImage.app (op ⦋0⦌) U)
  have hSfU : (sliceOver (f.inverseImage.app (op ⦋0⦌) U)).Quasicategory :=
    ρ.sourceTopos.quasicategory_ambient
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  obtain ⟨M, hM, i, t, k, hi, hk, w, o, α, hmono, ht, hit, ho, htα, hkα, hpo, hmate, hcomp⟩ :=
    exists_strictMateComparison f π η hη ρ θ hθ
  have := hM.quasicategory_ambient
  have htc : categoricalEquivalences t := categoricalEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]; exact ht)
  obtain ⟨σ, hσt⟩ := exists_section_of_trivialKanFibrations ht
  have hσc : categoricalEquivalences σ := categoricalEquivalences.of_postcomp σ t htc
    (hσt ▸ categoricalEquivalences.id_mem _)
  let u : Z ⟶ M := e ≫ σ
  have huc : categoricalEquivalences u := categoricalEquivalences.comp_mem _ _ he hσc
  have hut : u ≫ t = e := by simp only [u, Category.assoc, hσt, Category.comp_id]
  have hu : IsInverseImageFunctor u :=
    (isInverseImageFunctor_iff_isLTopMorphism hZ u).2 (isLTopMorphism_of_categoricalEquivalence huc)
  have hpu_i : AreHomotopic (p.inverseImage ≫ u) i := by
    refine areHomotopic_of_comp_categoricalEquivalence_right htc ?_
    rw [Category.assoc, hut, hit]
    exact hInv
  have hφ_iso : IsIso (homMk (lTopEdge (X := .of hZ) (Y := .of hM) hu)) :=
    isIso_homMk_lTopEdge_of_categoricalEquivalence hu huc
  have hφ_equiv : IsEquivalenceEdge
      (SSet.yonedaEquiv.symm (lTopEdge (X := .of hZ) (Y := .of hM) hu).edge) := by
    have key : ∀ {x y x' y' : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e₁ : Edge x y) (e₂ : Edge x' y'),
        e₁.edge = e₂.edge → IsIso (homMk e₁) → IsIso (homMk e₂) := by
      rintro x y x' y' ⟨e₁, rfl, rfl⟩ ⟨e₂, rfl, rfl⟩ rfl h; exact h
    exact key _ _ (Equiv.apply_symm_apply _ _).symm hφ_iso
  have hcomp_ho :
      homMk (lTopEdge (X := .of hX) (Y := .of hZ) (.of_geometricMorphism p)) ≫
        homMk (lTopEdge (X := .of hZ) (Y := .of hM) hu) =
      homMk (lTopEdge (X := .of hX) (Y := .of hM) hi) := by
    rw [homMk_lTopEdge_comp]
    exact homMk_lTopEdge_eq_of_areHomotopic hpu_i
  obtain ⟨cs⟩ := compStruct_of_homMk_comp_eq hcomp_ho
  let τ : (Δ[2] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm cs.simplex
  have hτ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (lTopEdge (X := .of p.targetTopos) (Y := .of p.sourceTopos)
        (.of_geometricMorphism p)).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₂]
  have hτ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ =
      SSet.yonedaEquiv.symm (lTopEdge (X := .of p.sourceTopos) (Y := .of hM) hu).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₀]
  have hsides := isSquareWithSides_lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
    (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
    (.of_geometricMorphism ρ) hk w
  have hτ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ =
      vert 0 ≫ lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
        (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
        (.of_geometricMorphism ρ) hk w := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, cs.d₁]
    exact hsides.top
  have hhoriz_s : horiz 0 ≫ lTopSquare (X := .of π.targetTopos) (Y := .of ρ.targetTopos)
      (M := .of hM) (D := .of ρ.sourceTopos) (.of_geometricMorphism f) hi
      (.of_geometricMorphism ρ) hk w =
      SSet.yonedaEquiv.symm (lTopEdge (X := .of f.targetTopos) (Y := .of f.sourceTopos)
        (.of_geometricMorphism f)).edge :=
    hsides.left.symm
  have hab : stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm (lTopEdge (X := .of f.targetTopos) (Y := .of f.sourceTopos)
        (.of_geometricMorphism f)).edge =
      stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm (lTopEdge (X := .of p.targetTopos) (Y := .of p.sourceTopos)
        (.of_geometricMorphism p)).edge :=
    (lTopEdge (X := .of f.targetTopos) (Y := .of f.sourceTopos)
      (.of_geometricMorphism f)).δ_one_yonedaEquiv_symm.trans
      (lTopEdge (X := .of p.targetTopos) (Y := .of p.sourceTopos)
        (.of_geometricMorphism p)).δ_one_yonedaEquiv_symm.symm
  let H := spanEquivalenceCylinder hab τ hτ₂ hτ₁
  refine ⟨⟨U, hSU, hSfU, π, η, hη, e, he, hInv, ρ, θ, hθ, M, hM, i, t, k, hi, hk, w, o, α,
    hmono, ht, hit, ho, htα, hkα, hpo, hmate, hcomp, u, hu, huc, hut, hpu_i, hφ_iso, hφ_equiv,
    τ, H, hhoriz_s, hτ₂, hτ₀, hτ₁, ι₀_spanEquivalenceCylinder hab τ hτ₂ hτ₁, ?_,
    spanEquivalenceCylinder_leg1 hab τ hτ₂ hτ₁, spanEquivalenceCylinder_leg2 hab τ hτ₂ hτ₁, ?_,
    isEquivalenceCylinder_spanEquivalenceCylinder hab τ hτ₂ hτ₀ hτ₁ hφ_equiv⟩⟩
  · rw [ι₁_spanEquivalenceCylinder, square_initialSpan_eq]
    apply horn₂₀.isPushout.hom_ext
    · rw [horn20_ι₀₁_spanOfLegs, horn20_ι₀₁_spanOfLegs, hhoriz_s]
    · rw [horn20_ι₀₂_spanOfLegs, horn20_ι₀₂_spanOfLegs]
  · rw [spanEquivalenceCylinder_leg2, triangle10_vertSquare]

/-- Packaged span equivalence matching an arbitrary span `(a, b)` in `LTop.{u}` (with `b` étale,
no strict source equality assumed) to the strict slice model of `exists_strictMateComparison`. -/
private structure EtaleSpanEquivalence
    (a b : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b) where
  X : SSet.{u + 1}
  Y : SSet.{u + 1}
  Z : SSet.{u + 1}
  f : GeometricMorphism.{u, u + 1} Y X
  p : GeometricMorphism.{u, u + 1} Z X
  hp : p.IsEtale
  transport : StrictSliceSpanTransport f p
  horiz_eq : horiz 0 ≫ transport.strictSquare = a
  τ_δ₂ : stdSimplex.δ (2 : Fin 3) ≫ transport.τ = b
  H_ι₀ : SSet.ι₀ ≫ transport.H = spanOfLegs a b hab
  H_leg1 : (horn₂₀.ι₀₁ ▷ (Δ[1] : SSet.{u + 2})) ≫ transport.H =
    fst (Δ[1] : SSet.{u + 2}) Δ[1] ≫ a

/-- Match an arbitrary initial span `(a, b)` in `LTop.{u}` whose vertical leg `b` is étale
(`b ∈ LTop^ét`) to the strict slice model supplied by `StrictTransfer.exists_strictMateComparison`.
No strict source equality is assumed on `a` or `b`. -/
private theorem exists_etaleSpanEquivalence
    (a b : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))
    (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (hb : SSet.yonedaEquiv b ∈ lTopEt.{u}.obj (op ⦋1⦌)) :
    Nonempty (EtaleSpanEquivalence a b hab) := by
  let x₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a)
  let y₀ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ a)
  let z₀ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ b)
  let X₀ := lTopStrictOfVertex x₀
  let Y₀ := lTopStrictOfVertex y₀
  let Z₀ := lTopStrictOfVertex z₀
  have ha_src : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) (SSet.yonedaEquiv a) = lTopVertex X₀ := by
    rw [lTopVertex_lTopStrictOfVertex, ← stdSimplex.yonedaEquiv_δ_comp]
  have ha_tgt : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) (SSet.yonedaEquiv a) = lTopVertex Y₀ := by
    rw [lTopVertex_lTopStrictOfVertex, ← stdSimplex.yonedaEquiv_δ_comp]
  have hb_src : (LTop.{u} : SSet.{u + 2}).δ (1 : Fin 2) (SSet.yonedaEquiv b) = lTopVertex X₀ := by
    rw [lTopVertex_lTopStrictOfVertex, ← stdSimplex.yonedaEquiv_δ_comp, ← hab]
  have hb_tgt : (LTop.{u} : SSet.{u + 2}).δ (0 : Fin 2) (SSet.yonedaEquiv b) = lTopVertex Z₀ := by
    rw [lTopVertex_lTopStrictOfVertex, ← stdSimplex.yonedaEquiv_δ_comp]
  let ea : Edge (lTopVertex X₀) (lTopVertex Y₀) := Edge.mk (SSet.yonedaEquiv a) ha_src ha_tgt
  let eb : Edge (lTopVertex X₀) (lTopVertex Z₀) := Edge.mk (SSet.yonedaEquiv b) hb_src hb_tgt
  obtain ⟨f, -, hf_edge⟩ := exists_geometricMorphism_of_lTopEdge ea
  obtain ⟨p, hp_inv, hp_edge⟩ := exists_geometricMorphism_of_lTopEdge eb
  have hp : p.IsEtale := isEtale_of_mem_lTopEt eb hb p hp_inv
  have hEdgeEq : ∀ {A B A' B' : LTopStrict.{u}} (hA : A = A') (hB : B = B')
      {g : A.val.1 ⟶ B.val.1} (hg : IsInverseImageFunctor g)
      {g' : A'.val.1 ⟶ B'.val.1} (hg' : IsInverseImageFunctor g')
      (he : Edge (lTopVertex A') (lTopVertex B')),
      HEq g g' → lTopEdge (X := A') (Y := B') hg' = he →
      (lTopEdge (X := A) (Y := B) hg).edge = he.edge := by
    rintro A B _ _ rfl rfl g hg g' hg' he hgg' hle
    cases eq_of_heq hgg'
    exact congrArg Edge.edge hle
  have ha_eq : SSet.yonedaEquiv.symm (lTopEdge (X := .of f.targetTopos) (Y := .of f.sourceTopos)
      (.of_geometricMorphism f)).edge = a := by
    rw [hEdgeEq (lTopStrict_of_eq X₀) (lTopStrict_of_eq Y₀)
      (.of_geometricMorphism f) (.of_geometricMorphism f) ea HEq.rfl hf_edge]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv a
  have hb_eq : SSet.yonedaEquiv.symm (lTopEdge (X := .of p.targetTopos) (Y := .of p.sourceTopos)
      (.of_geometricMorphism p)).edge = b := by
    rw [hEdgeEq (lTopStrict_of_eq X₀) (lTopStrict_of_eq Z₀)
      (.of_geometricMorphism p) (.of_geometricMorphism p) eb HEq.rfl hp_edge]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv b
  obtain ⟨d⟩ := exists_strictSliceSpanTransport f p hp
  refine ⟨⟨X₀.val.1, Y₀.val.1, Z₀.val.1, f, p, hp, d,
    d.horiz_s.trans ha_eq, d.τ_δ₂.trans hb_eq, ?_, by rw [d.H_leg1, ha_eq]⟩⟩
  rw [d.H_ι₀]
  apply horn₂₀.isPushout.hom_ext
  · rw [horn20_ι₀₁_spanOfLegs, horn20_ι₀₁_spanOfLegs, ha_eq]
  · rw [horn20_ι₀₂_spanOfLegs, horn20_ι₀₂_spanOfLegs, hb_eq]

/-- Packaged transport of an arbitrary square `t₀ : Sq ⟶ LTop.{u}` with étale vertical leg
`vert 0 ≫ t₀` to a square `t'` whose initial span agrees strictly with the strict slice model
`s` of `exists_strictMateComparison`, retaining the exact prism `P`, span equivalence `H`, and
specified triangle `τ`. No comparison at the fourth corner or mate invariance is performed. -/
private structure EtaleSquareSpanTransport
    (t₀ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2})) where
  span : EtaleSpanEquivalence (horiz 0 ≫ t₀) (vert 0 ≫ t₀) (span_source_eq t₀)
  sq : SquareTransportData t₀ (φ := span.transport.φEdge) span.transport.τ span.transport.τ_δ₁
  H_ι₀_sq : SSet.ι₀ ≫ span.transport.H =
    simplicialJoinInl _ _ ≫ horn20RightConeIsoSquare.hom ≫ t₀
  horiz_match : horiz 0 ≫ span.transport.strictSquare = horiz 0 ≫ sq.t'
  vert_match : vert 0 ≫ span.transport.strictSquare = vert 0 ≫ sq.t'
  prism_δ₂_H : stdSimplex.δ (2 : Fin 3) ≫ sq.prism =
    curry ((horn₂₀.ι₀₂ ▷ (Δ[1] : SSet.{u + 2})) ≫ span.transport.H)

private theorem exists_etaleSquareSpanTransport
    (t₀ : Sq.{u + 2} ⟶ (LTop.{u} : SSet.{u + 2}))
    (hb : SSet.yonedaEquiv (vert 0 ≫ t₀) ∈ lTopEt.{u}.obj (op ⦋1⦌)) :
    Nonempty (EtaleSquareSpanTransport t₀) := by
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  obtain ⟨sp⟩ := exists_etaleSpanEquivalence (horiz 0 ≫ t₀) (vert 0 ≫ t₀) (span_source_eq t₀) hb
  let sq := transportSquareOfTriangle t₀ sp.transport.τ sp.τ_δ₂ sp.transport.τ_δ₀
    sp.transport.τ_δ₁ sp.transport.hφ_equiv
  exact ⟨⟨sp, sq, sp.H_ι₀.trans (square_initialSpan_eq t₀).symm,
    sp.horiz_eq.trans sq.horiz0_eq.symm, sq.vert0_eq.symm,
    sq.prism_δ₂.trans (congrArg curry sp.transport.H_leg2.symm)⟩⟩

/-! ### Section 4: Moving (nonconstant) witness in `LTop.{0}` -/

private theorem quasicategory_of_iso_local {A B : SSet.{v}} [B.Quasicategory] (e : A ≅ B) :
    A.Quasicategory := by
  have : IsIso e.hom := Iso.isIso_hom e
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

private theorem not_categoricalEquivalence_slice_empty
    (π : GeometricMorphism.{0, 1} (sliceOver (spaces.ofKan presheaves.emptySpace.{0})) spaces.{0}) :
    ¬ categoricalEquivalences π.inverseImage := by
  intro hπCat
  have hX : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  have := hX.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  let U : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}
  have hU_init : IsInitial spaces.{0} U :=
    (isInitial_spaces_iff_isEmpty U).2 ⟨fun x ↦ x.elim⟩
  have hEquiv : (mapHomotopyCategory π.inverseImage).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      hπCat).isEquivalence_mapHomotopyCategory
  have hAllIso (x : (sliceOver U) _⦋0⦌) :
      Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk (overcategoryVertex (Edge.id U))) := by
    have hEmpty : IsEmpty ((spaces.vertexEquiv ((sliceProj U).app (op ⦋0⦌) x)).obj _⦋0⦌) := by
      let e : Edge ((sliceProj U).app (op ⦋0⦌) x) U := structEdge U x
      let m := spacesHom (e.ofEq (spaces.ofKan_vertexEquiv _).symm rfl)
      exact ⟨fun pt ↦ (m.hom.app (op ⦋0⦌) pt).elim⟩
    have hInit : IsInitial spaces.{0} ((sliceProj U).app (op ⦋0⦌) x) :=
      (isInitial_spaces_iff_isEmpty _).2 hEmpty
    obtain ⟨tFin⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_overcategoryVertex_id U)).isTerminal_homotopyCategory
    let φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk (overcategoryVertex (Edge.id U)) :=
      tFin.from _
    obtain ⟨tInit⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2 hInit).isInitial_homotopyCategory
    obtain ⟨eφ, heφ⟩ := exists_homMk_eq φ
    have hProjIso : IsIso (homMk (eφ.map (sliceProj U))) := by
      have hEqU : (sliceProj U).app (op ⦋0⦌) (overcategoryVertex (Edge.id U)) = U :=
        simplicialOvercategoryProjection_overcategoryVertex (Edge.id U)
      have hTargetInit : IsInitial spaces.{0}
          ((sliceProj U).app (op ⦋0⦌) (overcategoryVertex (Edge.id U))) := hEqU.symm ▸ hU_init
      obtain ⟨tTgt⟩ := ((SimplicialMap.isHInitial_iff_isInitial _).2
        hTargetInit).isInitial_homotopyCategory
      exact isIso_of_isInitial tInit tTgt _
    have : IsIso (homMk eφ) :=
      isIso_homMk_of_isRightFibration (sliceProj U)
        (isRightFibration_simplicialOvercategoryProjection _) eφ hProjIso
    rw [heφ] at this
    exact ⟨asIso φ⟩
  let pt : spaces.{0} _⦋0⦌ := spaces.ofKan onePointSpace.{0}
  obtain ⟨i₁⟩ := hAllIso (π.inverseImage.app (op ⦋0⦌) pt)
  obtain ⟨i₂⟩ := hAllIso (π.inverseImage.app (op ⦋0⦌) U)
  have hIsoSpaces : HomotopyCategory.mk pt ≅ HomotopyCategory.mk U :=
    (mapHomotopyCategory π.inverseImage).preimageIso (i₁ ≪≫ i₂.symm)
  obtain ⟨ePtU, -⟩ := exists_homMk_eq hIsoSpaces.hom
  exact ((spacesHom ePtU).hom.app (op ⦋0⦌) PUnit.unit).elim

-- The moving example reduces the slice comparison at the empty space.
set_option maxHeartbeats 400000 in
/-- Nonconstant witness in `LTop.{0}`: takes `X = spaces.{0}`, `a = id_X`, and a non-equivalence
étale vertical leg `b` with arbitrary non-slice domain topos `Z = (spaces_{/∅}) ⊗ Δ[0]`
(`a ≠ b`), verifying that `exists_etaleSpanEquivalence` applies directly without assuming a strict
source equality or slice domain. -/
private theorem moving_etaleSpan_witness :
    ∃ (a b : (Δ[1] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}))
      (hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b),
      a ≠ b ∧
      SSet.yonedaEquiv b ∈ lTopEt.{0}.obj (op ⦋1⦌) ∧
      Nonempty (EtaleSpanEquivalence a b hab) := by
  have hX : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  have := hX.quasicategory_ambient
  let U : spaces.{0} _⦋0⦌ := spaces.ofKan presheaves.emptySpace.{0}
  obtain ⟨π, hπ, -⟩ := hX.exists_geometricMorphism_slice U
  have hY : IsInfinityTopos.{0, 1} (sliceOver U) := π.sourceTopos
  have := hY.quasicategory_ambient
  let Z : SSet.{1} := sliceOver U ⊗ (Δ[0] : SSet.{1})
  let eIso : Z ≅ sliceOver U :=
    { hom := fst (sliceOver U) Δ[0]
      inv := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from (sliceOver U))
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by simp }
  have : Z.Quasicategory := quasicategory_of_iso_local eIso
  have : IsIso eIso.hom := Iso.isIso_hom eIso
  have : IsIso eIso.inv := Iso.isIso_inv eIso
  have heCat : categoricalEquivalences eIso.hom := categoricalEquivalences.of_isIso eIso.hom
  have heInvCat : categoricalEquivalences eIso.inv := categoricalEquivalences.of_isIso eIso.inv
  have hZ : IsInfinityTopos.{0, 1} Z := isInfinityTopos_of_categoricalEquivalence heInvCat hY
  let pInv : spaces.{0} ⟶ Z := π.inverseImage ≫ eIso.inv
  let pPush : Z ⟶ spaces.{0} := eIso.hom ≫ π.pushforward
  have hpAdj : IsQuasicategoryLeftAdjoint pInv pPush :=
    isQuasicategoryLeftAdjoint_comp π.inverseImage eIso.inv π.pushforward eIso.hom π.adjunction
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Iso.inv_hom_id]; exact AreHomotopic.refl _)
        (by rw [Iso.hom_inv_id]; exact AreHomotopic.refl _))
  have hpLex : IsLeftExact pInv :=
    π.leftExact.comp ((isInverseImageFunctor_iff_isLTopMorphism hY eIso.inv).2
      (isLTopMorphism_of_categoricalEquivalence heInvCat)).2
  let p : GeometricMorphism.{0, 1} Z spaces.{0} := ⟨hZ, hX, pPush, pInv, hpAdj, hpLex⟩
  have hpEt : p.IsEtale := ⟨SSet.const U, eIso.hom, heCat, by
    have hcomp : p.inverseImage ≫ eIso.hom = π.inverseImage := by
      change (π.inverseImage ≫ eIso.inv) ≫ eIso.hom = π.inverseImage
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hcomp.symm ▸ hπ⟩
  have hidInv : IsInverseImageFunctor (𝟙 spaces.{0}) :=
    (isInverseImageFunctor_iff_isLTopMorphism hX (𝟙 spaces.{0})).2 (isLTopMorphism_id _)
  let aEdge : Edge (lTopVertex (.of hX)) (lTopVertex (.of hX)) := lTopEdge hidInv
  let bEdge : Edge (lTopVertex (.of hX)) (lTopVertex (.of hZ)) :=
    lTopEdge (.of_geometricMorphism p)
  let a : (Δ[1] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}) := SSet.yonedaEquiv.symm aEdge.edge
  let b : (Δ[1] : SSet.{2}) ⟶ (LTop.{0} : SSet.{2}) := SSet.yonedaEquiv.symm bEdge.edge
  have hab : stdSimplex.δ (1 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b :=
    aEdge.δ_one_yonedaEquiv_symm.trans bEdge.δ_one_yonedaEquiv_symm.symm
  have hne : a ≠ b := by
    intro h
    have haIso : IsIso (homMk aEdge) :=
      isIso_homMk_lTopEdge_of_categoricalEquivalence hidInv (categoricalEquivalences.id_mem _)
    have hbIso : IsIso (homMk bEdge) := by
      have heq : aEdge.edge = bEdge.edge := SSet.yonedaEquiv.symm.injective h
      have key : ∀ {x y x' y' : (LTop.{0} : SSet.{2}) _⦋0⦌} (e₁ : Edge x y) (e₂ : Edge x' y'),
          e₁.edge = e₂.edge → IsIso (homMk e₁) → IsIso (homMk e₂) := by
        rintro x y x' y' ⟨e₁, rfl, rfl⟩ ⟨e₂, rfl, rfl⟩ rfl h; exact h
      exact key aEdge bEdge heq haIso
    have hpCat : categoricalEquivalences p.inverseImage := by
      have h1 := (isIso_homMk_LTop_iff bEdge).1 hbIso
      have h2 := (edgeInverseImage_eq_lTopEdgeFunctor_aux bEdge
        (fun {A B} F ↦ categoricalEquivalences F)).1 h1
      rwa [lTopEdgeFunctor_lTopEdge] at h2
    have hπCat : categoricalEquivalences π.inverseImage := by
      have hcomp : p.inverseImage ≫ eIso.hom = π.inverseImage := by
        change (π.inverseImage ≫ eIso.inv) ≫ eIso.hom = π.inverseImage
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← hcomp]
      exact categoricalEquivalences.comp_mem _ _ hpCat heCat
    exact not_categoricalEquivalence_slice_empty π hπCat
  have hb_mem : SSet.yonedaEquiv b ∈ lTopEt.{0}.obj (op ⦋1⦌) := by
    rw [Equiv.apply_symm_apply]
    refine (edge_mem_lTopEt_iff bEdge).2 ?_
    refine (edgeInverseImage_eq_lTopEdgeFunctor_aux bEdge
      (fun {A B} F ↦ IsEtaleLeftGeometricMorphism.{0, 1} F)).2 ?_
    rw [lTopEdgeFunctor_lTopEdge]
    exact (isEtaleLeftGeometricMorphism_inverseImage_iff p).2 hpEt
  exact ⟨a, b, hab, hne, hb_mem, exists_etaleSpanEquivalence a b hab hb_mem⟩

end
end HigherToposTheory.ShiftSection
