module

public import HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift
public import HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
public import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
public import HigherToposTheory.Chapter6.AdjunctionUniverseLift
public import HigherToposTheory.Chapter6.UniversalCartesianTransport
public import HigherToposTheory.Chapter7.ToposShape.ShapeFunctorRTop
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.PointFatJoinComparison
import all HigherToposTheory.Chapter3.CatInfinity

/-!
# The universal bicartesian fibration over `RTopᵒᵖ`

To construct the coherent functor of ∞-categories `RTop_{/𝒮} ⟶ Pro(𝒮)` of
[HTT Remark 7.1.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=732), we pull back the
ambient universal Cartesian fibration `ambientUniversalProjection.{u + 1}` of HTT §3.3.2 along the
inclusion `rTop.{u}.op ⟶ largeCatInfinity.{u}.op ≅ ambientOppositeCatInfinity.{u + 1}`.

* `rTopUniversalProjection`: the pulled-back projection `rTopUniversalFibration ⟶ rTopᵒᵖ`.
* `isCartesianFibration_rTopUniversalProjection`: it is a Cartesian fibration by pullback stability
  of Cartesian fibrations.
* `isCocartesianFibration_rTopUniversalProjection`: every edge of `rTop` is the pushforward of a
  geometric morphism and therefore admits a left adjoint, so by HTT Corollary 5.2.2.5
  (`IsCartesianFibration.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint`)
  the fibration is also coCartesian.
* `rTopSpacesFiberComparison` and `rTopSpacesFiberInverse`: categorical equivalence identifying the
  strict fiber over `𝒮` with the universe-lifted ∞-category of spaces `(uliftFunctor).obj 𝒮`.
* `rTopOverSpacesOpCylinder`: the canonical cylinder `Δ¹ × (RTop_{/𝒮})ᵒᵖ ⟶ RTopᵒᵖ` sending
  `{0} × (RTop_{/𝒮})ᵒᵖ` constantly to `𝒮`, `{1} × (RTop_{/𝒮})ᵒᵖ` to the opposite of the projection
  `RTop_{/𝒮} ⟶ RTop`, and each fiber `Δ¹ × {qᵒᵖ}` to the opposite edge of `q : X ⟶ 𝒮`.
* `uliftIhomIso` and `uliftOpIso`: strict simplicial isomorphisms commuting `SSet.uliftFunctor`
  with `ihom` and `op`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

/-! ### Universe-lifting isomorphisms for products, opposites, and `ihom` -/

/-- `SSet.uliftFunctor` preserves chosen binary products strictly up to isomorphism. -/
@[expose] def uliftProdIso (X Y : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj (X ⊗ Y) ≅
      (SSet.uliftFunctor.{v, u}).obj X ⊗ (SSet.uliftFunctor.{v, u}).obj Y :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun p ↦ (ULift.up p.down.1, ULift.up p.down.2)
      invFun := fun p ↦ ULift.up (p.1.down, p.2.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

@[simp]
theorem uliftProdIso_hom_fst (X Y : SSet.{u}) :
    (uliftProdIso.{u, v} X Y).hom ≫ fst _ _ = (SSet.uliftFunctor.{v, u}).map (fst X Y) :=
  rfl

@[simp]
theorem uliftProdIso_hom_snd (X Y : SSet.{u}) :
    (uliftProdIso.{u, v} X Y).hom ≫ snd _ _ = (SSet.uliftFunctor.{v, u}).map (snd X Y) :=
  rfl

/-- `SSet.uliftFunctor` commutes with taking opposite simplicial sets. -/
@[expose] def uliftOpIso (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).op ≅ (SSet.uliftFunctor.{v, u}).obj X.op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

theorem uliftOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) ≫ (uliftOpIso.{u, v} Y).hom =
      (uliftOpIso.{u, v} X).hom ≫ (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) :=
  rfl

private theorem uliftStdIso_hom_naturality {d e : SimplexCategory} (f : d ⟶ e) :
    (SSet.uliftFunctor.{v, u}).map (stdSimplex.map f) ≫ (uliftStdIso.{u, v} e).hom =
      (uliftStdIso.{u, v} d).hom ≫ stdSimplex.map f :=
  rfl

private def uliftIhomSimplexEquiv (X Y : SSet.{u}) (d : SimplexCategory) :
    (((ihom ((SSet.uliftFunctor.{v, u}).obj X)).obj ((SSet.uliftFunctor.{v, u}).obj Y)).obj (op d)) ≃
      (((SSet.uliftFunctor.{v, u}).obj ((ihom X).obj Y)).obj (op d)) :=
  let L := SSet.uliftFunctor.{v, u}
  let eTensor : L.obj (X ⊗ stdSimplex.obj d) ≅ L.obj X ⊗ stdSimplex.obj d :=
    uliftProdIso.{u, v} X (stdSimplex.obj d) ≪≫
      tensorIso (Iso.refl (L.obj X)) (uliftStdIso.{u, v} d)
  (SSet.yonedaEquiv.symm.trans
    ((ihom.adjunction (L.obj X)).homEquiv (stdSimplex.obj d) (L.obj Y)).symm).trans
    (((eTensor.homCongr (Iso.refl (L.obj Y))).symm.trans
      (fullyFaithfulSSetULift.{u, v}.homEquiv).symm).trans
      (((ihom.adjunction X).homEquiv (stdSimplex.obj d) Y).trans
        (SSet.yonedaEquiv.trans Equiv.ulift.symm)))

set_option backward.isDefEq.respectTransparency false in
/-- `SSet.uliftFunctor` commutes with internal Hom `ihom` strictly up to isomorphism. -/
def uliftIhomIso (X Y : SSet.{u}) :
    (ihom ((SSet.uliftFunctor.{v, u}).obj X)).obj ((SSet.uliftFunctor.{v, u}).obj Y) ≅
      (SSet.uliftFunctor.{v, u}).obj ((ihom X).obj Y) :=
  NatIso.ofComponents (fun d ↦ (uliftIhomSimplexEquiv.{u, v} X Y d.unop).toIso) (by
    intro d e g
    let L := SSet.uliftFunctor.{v, u}
    let ff := fullyFaithfulSSetULift.{u, v}
    apply ConcreteCategory.hom_ext
    intro s
    apply congrArg ULift.up
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry (ff.preimage
        ((uliftProdIso X (stdSimplex.obj e.unop)).hom ≫
          (L.obj X ◁ (uliftStdIso e.unop).hom) ≫
            uncurry (SSet.yonedaEquiv.symm (((ihom (L.obj X)).obj (L.obj Y)).map g.unop.op s)))))) =
      SSet.yonedaEquiv.symm (((ihom X).obj Y).map g.unop.op
        (SSet.yonedaEquiv (curry (ff.preimage ((uliftProdIso X (stdSimplex.obj d.unop)).hom ≫
          (L.obj X ◁ (uliftStdIso d.unop).hom) ≫ uncurry (SSet.yonedaEquiv.symm s))))))
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_naturality_left,
      ← SSet.yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry]
    apply ff.map_injective
    rw [Functor.map_comp, ff.map_preimage, ff.map_preimage]
    have hNat : (uliftProdIso X (stdSimplex.obj e.unop)).hom ≫
        (L.obj X ◁ (uliftStdIso e.unop).hom) ≫ (L.obj X ◁ stdSimplex.map g.unop) =
        L.map (X ◁ stdSimplex.map g.unop) ≫
          (uliftProdIso X (stdSimplex.obj d.unop)).hom ≫ (L.obj X ◁ (uliftStdIso d.unop).hom) := by
      apply SSet.hom_ext
      intro k
      apply ConcreteCategory.hom_ext
      intro p
      rfl
    simpa only [Category.assoc] using congrArg (· ≫ uncurry (SSet.yonedaEquiv.symm s)) hNat)

private theorem uncurry_functionSpaceVertexEquiv {X Y : SSet.{u}} (f : X ⟶ Y) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X Y f)) =
      fst X (Δ[0] : SSet.{u}) ≫ f := by
  have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X Y f) =
      (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀).inv ≫
        curry ((ρ_ X).hom ≫ f) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h0, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- On vertices, `uliftIhomIso` matches `functionSpaceVertexEquiv` with `SSet.uliftFunctor.map`. -/
theorem uliftIhomIso_hom_app_vertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    (uliftIhomIso.{u, v} X Y).hom.app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{v, u}).map f)) =
      ULift.up (functionSpaceVertexEquiv X Y f) := by
  let L := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  apply congrArg ULift.up
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  change uncurry (curry (ff.preimage ((uliftProdIso X (Δ[0] : SSet.{u})).hom ≫
    (L.obj X ◁ (uliftStdIso ⦋0⦌).hom) ≫
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (L.obj X) (L.obj Y) (L.map f)))))) =
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X Y f))
  rw [uncurry_curry]
  apply ff.map_injective
  rw [ff.map_preimage, uncurry_functionSpaceVertexEquiv, uncurry_functionSpaceVertexEquiv,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  congr 1

/-- On vertices, `uliftIhomIso` recovers the underlying functor via `fullyFaithfulSSetULift`. -/
theorem uliftIhomIso_inv_app_vertex {X Y : SSet.{u}} (f : X ⟶ Y) :
    (uliftIhomIso.{u, v} X Y).inv.app (op ⦋0⦌) (ULift.up (functionSpaceVertexEquiv X Y f)) =
      functionSpaceVertexEquiv _ _ ((SSet.uliftFunctor.{v, u}).map f) := by
  have h := uliftIhomIso_hom_app_vertex.{u, v} f
  have h' := congrArg ((uliftIhomIso.{u, v} X Y).inv.app (op ⦋0⦌)) h
  simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
    ConcreteCategory.id_apply] using h'.symm

/-- For any morphism `g : L.obj X ⟶ L.obj Y`, applying `uliftIhomIso.hom` to its vertex gives the
preimage of `g` under `fullyFaithfulSSetULift`. -/
theorem uliftIhomIso_hom_app_vertex_preimage {X Y : SSet.{u}}
    (g : (SSet.uliftFunctor.{v, u}).obj X ⟶ (SSet.uliftFunctor.{v, u}).obj Y) :
    (uliftIhomIso.{u, v} X Y).hom.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ g) =
      ULift.up (functionSpaceVertexEquiv X Y (fullyFaithfulSSetULift.{u, v}.preimage g)) := by
  conv_lhs => rw [← fullyFaithfulSSetULift.{u, v}.map_preimage g]
  exact uliftIhomIso_hom_app_vertex _

/-- Homotopic maps stay homotopic after universe lifting. -/
theorem areHomotopic_uliftFunctor_map {X Y : SSet.{u}} [Y.Quasicategory] {f g : X ⟶ Y}
    (h : AreHomotopic f g) :
    AreHomotopic ((SSet.uliftFunctor.{v, u}).map f) ((SSet.uliftFunctor.{v, u}).map g) := by
  have : ((SSet.uliftFunctor.{v, u}).obj Y).Quasicategory :=
    (quasicategory_ulift_iff Y).2 inferInstance
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
  obtain ⟨e⟩ := h
  let F := homotopyCategoryULiftUp.{v} ((ihom X).obj Y) ⋙
    mapHomotopyCategory (uliftIhomIso.{u, v} X Y).inv
  refine ⟨(eqToIso ?_).symm ≪≫ F.mapIso e ≪≫ eqToIso ?_⟩
  · change HomotopyCategory.mk ((uliftIhomIso.{u, v} X Y).inv.app (op ⦋0⦌)
        (ULift.up (functionSpaceVertexEquiv X Y f))) = _
    rw [uliftIhomIso_inv_app_vertex]
    rfl
  · change HomotopyCategory.mk ((uliftIhomIso.{u, v} X Y).inv.app (op ⦋0⦌)
        (ULift.up (functionSpaceVertexEquiv X Y g))) = _
    rw [uliftIhomIso_inv_app_vertex]
    rfl

/-! ### The universal bicartesian fibration over `RTopᵒᵖ` -/

/-- The inclusion `RTopᵒᵖ ⟶ ambientOppositeCatInfinity.{u + 1}` induced by `rTop ↪ largeCatInfinity`. -/
@[expose] def rTopOpToAmbient :
    (rTop.{u} : SSet.{u + 2}).op ⟶ ambientOppositeCatInfinity.{u + 1} :=
  SSet.opFunctor.map rTop.{u}.ι ≫ catInfinity.oppositeIso.{u + 1}.hom

/-- The total simplicial set of the universal bicartesian fibration over `RTopᵒᵖ`. -/
abbrev rTopUniversalFibration : SSet.{u + 2} :=
  pullback ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u}

/-- The universal projection `rTopUniversalFibration ⟶ RTopᵒᵖ`. -/
abbrev rTopUniversalProjection :
    rTopUniversalFibration.{u} ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  pullback.snd ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u}

/-- The universal projection over `RTopᵒᵖ` is a Cartesian fibration. -/
theorem isCartesianFibration_rTopUniversalProjection :
    IsCartesianFibration rTopUniversalProjection.{u} :=
  isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom rTopOpToAmbient.{u})
    isCartesianFibration_ambientUniversalProjection.{u + 1}

/-- The total space of `rTopUniversalProjection` is a quasicategory. -/
instance quasicategory_rTopUniversalFibration : rTopUniversalFibration.{u}.Quasicategory := by
  have : ((rTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
  have : InnerFibration rTopUniversalProjection.{u} :=
    isCartesianFibration_rTopUniversalProjection.innerFibration
  exact quasicategory_of_innerFibration rTopUniversalProjection.{u}

private theorem exists_homotopyInverse_of_equiv {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} (he : SSet.categoricalEquivalences e) :
    ∃ s : B ⟶ A, AreHomotopic (e ≫ s) (𝟙 A) ∧ AreHomotopic (s ≫ e) (𝟙 B) := by
  obtain ⟨s, h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  exact ⟨s, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

private theorem hasLeftAdjoint_of_areEquivalentFunctors {A B A' B' : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {g : B ⟶ A} {g' : B' ⟶ A'} (hEq : AreEquivalentFunctors g g')
    {f : A ⟶ B} (hadj : IsQuasicategoryLeftAdjoint f g) :
    ∃ f' : A' ⟶ B', IsQuasicategoryLeftAdjoint f' g' := by
  obtain ⟨b, a, hb, ha, hsq⟩ := hEq
  obtain ⟨a', ha₁, ha₂⟩ := exists_homotopyInverse_of_equiv ha
  obtain ⟨b', hb₁, hb₂⟩ := exists_homotopyInverse_of_equiv hb
  refine ⟨a' ≫ f ≫ b, ?_⟩
  have hAdjA : IsQuasicategoryLeftAdjoint a' a := isQuasicategoryLeftAdjoint_of_areHomotopic_id ha₂ ha₁
  have hAdjB : IsQuasicategoryLeftAdjoint b b' := isQuasicategoryLeftAdjoint_of_areHomotopic_id hb₁ hb₂
  have hComp : IsQuasicategoryLeftAdjoint (a' ≫ f ≫ b) (b' ≫ g ≫ a) :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjA
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj hAdjB)
  refine hComp.of_areHomotopic_right ?_
  have h1 : AreHomotopic (b' ≫ g ≫ a) (b' ≫ b ≫ g') := by
    simpa only [Category.assoc] using hsq.comp_left b'
  have h2 : AreHomotopic (b' ≫ b ≫ g') g' := by
    simpa only [Category.assoc, Category.id_comp] using hb₂.comp_right g'
  exact h1.trans h2

private theorem exists_edge_opposite_eq (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op) :
    ∃ (e₀ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})),
      e = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e₀ := by
  let e₀ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫
      SSet.opFunctorCompOpFunctorIso.hom.app _
  refine ⟨e₀, ?_⟩
  dsimp only [e₀]
  rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc]
  have hInv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
      (SSet.opFunctorCompOpFunctorIso.inv.app Δ[1]) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply SSet.opObjEquiv.injective
    apply stdSimplex.ext
    intro i
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, stdSimplex.opIso_inv_app_hom_apply,
      SSet.opFunctor_map, Equiv.apply_symm_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply,
      Fin.rev_rev]
    rfl
  rw [hInv, Category.assoc]
  have hNat : e ≫ SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op =
      SSet.opFunctorCompOpFunctorIso.inv.app Δ[1] ≫ SSet.opFunctor.map (SSet.opFunctor.map e) :=
    SSet.opFunctorCompOpFunctorIso.inv.naturality e
  rw [← Category.assoc, ← hNat, Category.assoc]
  have hId : SSet.opFunctorCompOpFunctorIso.inv.app (rTop.{u} : SSet.{u + 2}).op ≫
      SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app (rTop.{u} : SSet.{u + 2})) =
      𝟙 ((rTop.{u} : SSet.{u + 2}).op) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  rw [hId, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pullback_edge_iso {E S B : SSet.{u}} (p : E ⟶ S) (f : B ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ B) :
    ∃ (eTot : pullback (pullback.snd p f) e ≅ pullback p (e ≫ f))
      (e0 : pullback (pullback.snd p f) (edgeEndpointPoint e 0) ≅
        pullback p (edgeEndpointPoint (e ≫ f) 0))
      (e1 : pullback (pullback.snd p f) (edgeEndpointPoint e 1) ≅
        pullback p (edgeEndpointPoint (e ≫ f) 1)),
      eTot.hom ≫ pullback.snd p (e ≫ f) = pullback.snd (pullback.snd p f) e ∧
      (IntervalCorrespondence.ofEdge (pullback.snd p f) e).sourceInclusion ≫ eTot.hom =
        e0.hom ≫ (IntervalCorrespondence.ofEdge p (e ≫ f)).sourceInclusion ∧
      (IntervalCorrespondence.ofEdge (pullback.snd p f) e).targetInclusion ≫ eTot.hom =
        e1.hom ≫ (IntervalCorrespondence.ofEdge p (e ≫ f)).targetInclusion := by
  have hP := IsPullback.of_hasPullback p f
  have hE := IsPullback.of_hasPullback (pullback.snd p f) e
  have hPaste : IsPullback (pullback.fst (pullback.snd p f) e ≫ pullback.fst p f)
      (pullback.snd (pullback.snd p f) e) p (e ≫ f) := hE.paste_horiz hP
  let eTot : pullback (pullback.snd p f) e ≅ pullback p (e ≫ f) := hPaste.isoPullback
  have hE0_eq : edgeEndpointPoint e 0 ≫ f = edgeEndpointPoint (e ≫ f) 0 := by
    rw [edgeEndpointPoint_zero, edgeEndpointPoint_zero, Category.assoc]
  have hE1_eq : edgeEndpointPoint e 1 ≫ f = edgeEndpointPoint (e ≫ f) 1 := by
    rw [edgeEndpointPoint_one, edgeEndpointPoint_one, Category.assoc]
  have hPaste0 : IsPullback (pullback.fst (pullback.snd p f) (edgeEndpointPoint e 0) ≫ pullback.fst p f)
      (pullback.snd (pullback.snd p f) (edgeEndpointPoint e 0)) p (edgeEndpointPoint (e ≫ f) 0) := by
    rw [← hE0_eq]
    exact (IsPullback.of_hasPullback (pullback.snd p f) (edgeEndpointPoint e 0)).paste_horiz hP
  have hPaste1 : IsPullback (pullback.fst (pullback.snd p f) (edgeEndpointPoint e 1) ≫ pullback.fst p f)
      (pullback.snd (pullback.snd p f) (edgeEndpointPoint e 1)) p (edgeEndpointPoint (e ≫ f) 1) := by
    rw [← hE1_eq]
    exact (IsPullback.of_hasPullback (pullback.snd p f) (edgeEndpointPoint e 1)).paste_horiz hP
  let e0 := hPaste0.isoPullback
  let e1 := hPaste1.isoPullback
  refine ⟨eTot, e0, e1, hPaste.isoPullback_hom_snd, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hPaste.isoPullback_hom_fst]
      have h0 : (SimplicialCorrespondence.edgeEndpointFiberIso (pullback.snd p f) e 0).inv ≫
          pullback.fst (pullback.snd (pullback.snd p f) e) _ ≫ pullback.fst (pullback.snd p f) e =
          pullback.fst (pullback.snd p f) (edgeEndpointPoint e 0) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have h1 : (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ f) 0).inv ≫
          pullback.fst (pullback.snd p (e ≫ f)) _ ≫ pullback.fst p (e ≫ f) =
          pullback.fst p (edgeEndpointPoint (e ≫ f) 0) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      change (SimplicialCorrespondence.edgeEndpointFiberIso (pullback.snd p f) e 0).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        e0.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ f) 0).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _
      rw [← Category.assoc (pullback.fst _ _), ← Category.assoc _ _ (pullback.fst p f), h0, h1]
      exact hPaste0.isoPullback_hom_fst.symm
    · rw [Category.assoc, hPaste.isoPullback_hom_snd]
      change (SimplicialCorrespondence.edgeEndpointFiberIso (pullback.snd p f) e 0).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _ =
        e0.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ f) 0).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _
      rw [pullback.condition, pullback.condition]
      simp only [← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, hPaste.isoPullback_hom_fst]
      have h0 : (SimplicialCorrespondence.edgeEndpointFiberIso (pullback.snd p f) e 1).inv ≫
          pullback.fst (pullback.snd (pullback.snd p f) e) _ ≫ pullback.fst (pullback.snd p f) e =
          pullback.fst (pullback.snd p f) (edgeEndpointPoint e 1) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have h1 : (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ f) 1).inv ≫
          pullback.fst (pullback.snd p (e ≫ f)) _ ≫ pullback.fst p (e ≫ f) =
          pullback.fst p (edgeEndpointPoint (e ≫ f) 1) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      change (SimplicialCorrespondence.edgeEndpointFiberIso (pullback.snd p f) e 1).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
        e1.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ f) 1).inv ≫
          pullback.fst _ _ ≫ pullback.fst _ _
      rw [← Category.assoc (pullback.fst _ _), ← Category.assoc _ _ (pullback.fst p f), h0, h1]
      exact hPaste1.isoPullback_hom_fst.symm
    · rw [Category.assoc, hPaste.isoPullback_hom_snd]
      change (SimplicialCorrespondence.edgeEndpointFiberIso (pullback.snd p f) e 1).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _ =
        e1.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso p (e ≫ f) 1).inv ≫
          pullback.fst _ _ ≫ pullback.snd _ _
      rw [pullback.condition, pullback.condition]
      simp only [← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- Along any edge `e` of `RTopᵒᵖ` opposite to an edge `e₀` of `RTop`, any associated right functor
of `rTopUniversalProjection` along `e` is equivalent (`AreEquivalentFunctors`) to the lifted
pushforward of any geometric morphism representing `e₀`. -/
theorem areEquivalentFunctors_edgePullback_pushforward
    (e₀ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}))
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op)
    (he : e = (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e₀)
    (g : pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 1) ⟶
      pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0))
    (hg : (IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e).IsAssociatedRight g)
    (p : GeometricMorphism.{u, u + 1}
      (vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e₀).1))
      (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e₀).1)))
    (hpPush : AreHomotopic p.pushforward (edgeFunctor (SSet.yonedaEquiv e₀).1)) :
    AreEquivalentFunctors ((SSet.uliftFunctor.{u + 2, u + 1}).map p.pushforward) g := by
  let pU := ambientUniversalProjection.{u + 1}.hom
  let hpU := isCartesianFibration_ambientUniversalProjection.{u + 1}
  let hp := isCartesianFibration_rTopUniversalProjection.{u}
  let eAmb : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := e ≫ rTopOpToAmbient.{u}
  let M := IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e
  let N := IntervalCorrespondence.ofEdge pU eAmb
  have hM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hp
  have hN : IsCartesianFibration N.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ eAmb) hpU
  have : InnerFibration rTopUniversalProjection.{u} := hp.innerFibration
  have : InnerFibration pU := hpU.innerFibration
  obtain ⟨gN, hgN⟩ := N.exists_isAssociatedRight hN
  obtain ⟨eTot, e0, e1, hOver, hSrc, hTgt⟩ := exists_pullback_edge_iso pU rTopOpToAmbient.{u} e
  let gM := e1.hom ≫ gN ≫ e0.inv
  have hOverInv : eTot.inv ≫ M.projection = N.projection := by
    change eTot.inv ≫ pullback.snd (pullback.snd pU rTopOpToAmbient.{u}) e = pullback.snd pU eAmb
    rw [← hOver, Iso.inv_hom_id_assoc]
  have hSrcInv : N.sourceInclusion ≫ eTot.inv = e0.inv ≫ M.sourceInclusion := by
    apply (cancel_mono eTot.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hSrc,
      Iso.inv_hom_id_assoc]
  have hTgtInv : N.targetInclusion ≫ eTot.inv = e1.inv ≫ M.targetInclusion := by
    apply (cancel_mono eTot.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hTgt,
      Iso.inv_hom_id_assoc]
  have hgM : M.IsAssociatedRight gM := by
    obtain ⟨G, hG⟩ := hgN
    refine ⟨⟨(e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv, ?_, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, hOverInv, G.over, whiskerRight_snd]
    · have hFace0 : IntervalCorrespondence.intervalFace _ 0 ≫ e1.hom ▷ Δ[1] =
          e1.hom ≫ IntervalCorrespondence.intervalFace _ 0 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      calc
        IntervalCorrespondence.intervalFace _ 0 ≫ (e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv =
            (IntervalCorrespondence.intervalFace _ 0 ≫ e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv :=
          (Category.assoc _ _ _).symm
        _ = e1.hom ≫ (IntervalCorrespondence.intervalFace _ 0 ≫ G.hom) ≫ eTot.inv := by
          rw [hFace0, Category.assoc, Category.assoc]
        _ = e1.hom ≫ gN ≫ (N.sourceInclusion ≫ eTot.inv) := by
          rw [G.atSource, Category.assoc]
        _ = gM ≫ M.sourceInclusion := by
          rw [hSrcInv]; simp only [gM, Category.assoc]
    · have hFace1 : IntervalCorrespondence.intervalFace _ 1 ≫ e1.hom ▷ Δ[1] =
          e1.hom ≫ IntervalCorrespondence.intervalFace _ 1 := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
      calc
        IntervalCorrespondence.intervalFace _ 1 ≫ (e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv =
            (IntervalCorrespondence.intervalFace _ 1 ≫ e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv :=
          (Category.assoc _ _ _).symm
        _ = e1.hom ≫ (IntervalCorrespondence.intervalFace _ 1 ≫ G.hom) ≫ eTot.inv := by
          rw [hFace1, Category.assoc, Category.assoc]
        _ = e1.hom ≫ (N.targetInclusion ≫ eTot.inv) := by
          rw [G.atTarget]
        _ = M.targetInclusion := by
          rw [hTgtInv, Iso.hom_inv_id_assoc]
    · intro x
      have hx : IntervalCorrespondence.intervalEdge x ≫ (e1.hom ▷ Δ[1]) =
          IntervalCorrespondence.intervalEdge (e1.hom.app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge]
          rw [← Category.assoc, lift_fst, SSet.const_comp, lift_fst]
        · simp [IntervalCorrespondence.intervalEdge]
      have hComp : IntervalCorrespondence.intervalEdge x ≫ (e1.hom ▷ Δ[1]) ≫ G.hom ≫ eTot.inv =
          (IntervalCorrespondence.intervalEdge (e1.hom.app (op ⦋0⦌) x) ≫ G.hom) ≫ eTot.inv := by
        rw [← Category.assoc, ← Category.assoc, hx, Category.assoc]
      rw [hComp]
      have hCartN := hG (e1.hom.app (op ⦋0⦌) x)
      have hIsoPb : IsPullback eTot.hom M.projection N.projection (𝟙 _) :=
        IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact hOver⟩
      exact (hN.isCartesianEdge_iff_of_isPullback hIsoPb _).2 (by
        simpa [Category.assoc] using hCartN)
  have : (pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 0))
  have hgEq : AreHomotopic gM g := M.areHomotopic_of_isAssociatedRight hM hgM hg
  obtain ⟨u₁, u₀, hu₁, hu₀, hHom⟩ := ambientUniversalEdgePullback_areHomotopic.{u + 1} eAmb gN hgN
  have hEq1 : AreEquivalentFunctors ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (ambientOppositeEdgeFunctor eAmb)) gN :=
    ⟨u₁, u₀, hu₁, hu₀, hHom.symm⟩
  have hEq2 : AreEquivalentFunctors gN gM :=
    AreEquivalentFunctors.of_iso e1.symm e0.symm (by simp [gM])
  let s1 : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv e₀
  let A : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1 s1.1)
  let B : SmallQuasicategory.{u + 1} := catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0 s1.1)
  have hCatEdge : e₀ ≫ rTop.{u}.ι = catInfinityEdgeOf (C := A) (D := B) (edgeFunctor s1.1) := by
    have h1 : SSet.yonedaEquiv (e₀ ≫ rTop.{u}.ι) = s1.1 := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have h2 : coherentEdgeOfSimplex s1.1 =
        (catInfinity.edgeEquiv.{u + 1} A B).symm (edgeFunctor s1.1) :=
      ((catInfinity.edgeEquiv.{u + 1} A B).symm_apply_apply _).symm
    have h3 : (coherentEdgeOfSimplex s1.1).val = e₀ ≫ rTop.{u}.ι := by
      change SSet.yonedaEquiv.symm s1.1 = _
      rw [← h1, Equiv.symm_apply_apply]
    exact h3.symm.trans (congrArg Subtype.val h2)
  have heAmb_eq : eAmb = (stdSimplex.opIso ⦋1⦌).inv ≫
      SSet.opFunctor.map (catInfinityEdgeOf (C := A) (D := B) (edgeFunctor s1.1)) ≫
      catInfinity.oppositeIso.{u + 1}.hom := by
    dsimp only [eAmb, rTopOpToAmbient]
    rw [he, Category.assoc, ← Category.assoc (SSet.opFunctor.map e₀), ← SSet.opFunctor.map_comp,
      hCatEdge]
  have hEq3 : AreEquivalentFunctors (ambientOppositeEdgeFunctor eAmb) (edgeFunctor s1.1) := by
    rw [heAmb_eq]
    exact areEquivalentFunctors_ambientOppositeEdgeFunctor (C := A) (D := B) (edgeFunctor s1.1)
  have hEq4 : AreEquivalentFunctors p.pushforward (edgeFunctor s1.1) :=
    AreEquivalentFunctors.of_areHomotopic hpPush
  have : A.1.Quasicategory := A.2
  have : B.1.Quasicategory := B.2
  have : (ambientOppositeEdgeTarget eAmb).1.Quasicategory := (ambientOppositeEdgeTarget eAmb).2
  have : (ambientOppositeEdgeSource eAmb).1.Quasicategory := (ambientOppositeEdgeSource eAmb).2
  have hEq5 : AreEquivalentFunctors p.pushforward (ambientOppositeEdgeFunctor eAmb) :=
    hEq4.trans hEq3.symm
  have hEq5Lift : AreEquivalentFunctors
      ((SSet.uliftFunctor.{u + 2, u + 1}).map p.pushforward)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor eAmb)) := by
    obtain ⟨a, b, ha, hb, hab⟩ := hEq5
    refine ⟨(SSet.uliftFunctor.{u + 2, u + 1}).map a, (SSet.uliftFunctor.{u + 2, u + 1}).map b,
      categoricalEquivalences_uliftFunctor_map ha, categoricalEquivalences_uliftFunctor_map hb, ?_⟩
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact areHomotopic_uliftFunctor_map hab
  exact hEq5Lift.trans (hEq1.trans (hEq2.trans (AreEquivalentFunctors.of_areHomotopic hgEq)))

set_option backward.isDefEq.respectTransparency false in
/-- **The universal fibration over `RTopᵒᵖ` is also coCartesian.** Every edge of `RTop` is the
pushforward of a geometric morphism and thus admits a left adjoint; HTT Corollary 5.2.2.5
(`isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint`) therefore shows that
`rTopUniversalProjection` is a coCartesian fibration. -/
theorem isCocartesianFibration_rTopUniversalProjection :
    IsCocartesianFibration rTopUniversalProjection.{u} := by
  refine isCartesianFibration_rTopUniversalProjection.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint.2 ?_
  intro e
  obtain ⟨e₀, he⟩ := exists_edge_opposite_eq e
  let hp := isCartesianFibration_rTopUniversalProjection.{u}
  have : InnerFibration rTopUniversalProjection.{u} := hp.innerFibration
  let M := IntervalCorrespondence.ofEdge rTopUniversalProjection.{u} e
  have hM : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ e) hp
  obtain ⟨gM, hgM⟩ := M.exists_isAssociatedRight hM
  refine ⟨gM, hgM, ?_⟩
  let s1 : (rTop.{u} : SSet.{u + 2}) _⦋1⦌ := SSet.yonedaEquiv e₀
  obtain ⟨p, hpPush⟩ := isGeometricMorphismEdge_of_mem_rTop s1
  have hTotal := areEquivalentFunctors_edgePullback_pushforward e₀ e he gM hgM p (hpPush ▸ .refl _)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (vertexCarrier ((largeCatInfinity.{u}).δ 1 s1.1))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (vertexCarrier_quasicategory _)
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (vertexCarrier ((largeCatInfinity.{u}).δ 0 s1.1))).Quasicategory :=
    (quasicategory_ulift_iff _).2 (vertexCarrier_quasicategory _)
  have : (pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 0))
  have : (pullback rTopUniversalProjection.{u} (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} (edgeEndpointPoint e 1))
  exact hasLeftAdjoint_of_areEquivalentFunctors hTotal p.adjunction.ulift

/-! ### The strict fiber over `𝒮` -/

/-- The vertex `𝒮` viewed in `RTopᵒᵖ`. -/
abbrev spacesRTopOpVertex : ((rTop.{u} : SSet.{u + 2}).op) _⦋0⦌ :=
  opObjEquiv.symm spacesRTopVertex.{u}

/-- The point `Δ⁰ ⟶ RTopᵒᵖ` picking out `𝒮`. -/
abbrev spacesRTopOpPoint : (Δ[0] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
  SSet.const spacesRTopOpVertex.{u}

/-- The strict fiber of `rTopUniversalProjection` over the vertex `𝒮` in `RTopᵒᵖ`. -/
abbrev rTopSpacesFiber : SSet.{u + 2} :=
  pullback rTopUniversalProjection.{u} spacesRTopOpPoint.{u}

instance quasicategory_rTopSpacesFiber : rTopSpacesFiber.{u}.Quasicategory := by
  have : InnerFibration rTopUniversalProjection.{u} :=
    isCartesianFibration_rTopUniversalProjection.innerFibration
  have : InnerFibration (pullback.snd rTopUniversalProjection.{u} spacesRTopOpPoint.{u}) :=
    inferInstance
  exact quasicategory_of_innerFibration (pullback.snd rTopUniversalProjection.{u} spacesRTopOpPoint.{u})

/-- The strict fiber over `𝒮` is isomorphic to the strict fiber of `ambientUniversalProjection`
over the image of `𝒮`. -/
def rTopSpacesFiberToAmbientIso :
    rTopSpacesFiber.{u} ≅
      pullback ambientUniversalProjection.{u + 1}.hom
        (spacesRTopOpPoint.{u} ≫ rTopOpToAmbient.{u}) :=
  ((IsPullback.of_hasPullback rTopUniversalProjection.{u} spacesRTopOpPoint.{u}).paste_horiz
      (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom
        rTopOpToAmbient.{u})).isoPullback

private theorem coherentNerveVertexEquiv_spacesRTopOp :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (spacesRTopOpPoint.{u} ≫ rTopOpToAmbient.{u})) =
      op (toSmallQuasicategory isInfinityTopos_spaces.{u}) := by
  have h1 : SSet.yonedaEquiv (spacesRTopOpPoint.{u} ≫ rTopOpToAmbient.{u}) =
      catInfinity.oppositeIso.{u + 1}.hom.app (op ⦋0⦌)
        (opObjEquiv.symm spacesRTopVertex.{u}.1) := by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  rw [h1]
  have h2 := catInfinity.oppositeIso_vertex.{u + 1} spacesRTopVertex.{u}.1
  rw [h2]
  congr 1
  exact (catInfinity.vertexEquiv.{u + 1}).apply_symm_apply _

/-- Canonical categorical equivalence from the lifted ∞-category of spaces to the strict fiber
`rTopSpacesFiber` over `𝒮`. -/
def rTopSpacesFiberComparison :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} ⟶ rTopSpacesFiber.{u} :=
  eqToHom (by
    change (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (toSmallQuasicategory isInfinityTopos_spaces.{u}).1 = _
    rw [coherentNerveVertexEquiv_spacesRTopOp]; rfl) ≫
  ambientUniversalFiberComparison.{u + 1} (spacesRTopOpPoint.{u} ≫ rTopOpToAmbient.{u}) ≫
  rTopSpacesFiberToAmbientIso.{u}.inv

/-- `rTopSpacesFiberComparison` is a categorical equivalence. -/
theorem categoricalEquivalences_rTopSpacesFiberComparison :
    SSet.categoricalEquivalences rTopSpacesFiberComparison.{u} :=
  SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_ambientUniversalFiberComparison.{u + 1} _)
      (SSet.categoricalEquivalences.of_isIso _))

private theorem exists_rTopSpacesFiberInverse :
    ∃ v : rTopSpacesFiber.{u} ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u},
      AreHomotopic (rTopSpacesFiberComparison.{u} ≫ v) (𝟙 _) ∧
      AreHomotopic (v ≫ rTopSpacesFiberComparison.{u}) (𝟙 _) := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff spaces.{u}).2 (quasicategory_of_isInfinityTopos isInfinityTopos_spaces)
  exact exists_homotopyInverse_of_equiv categoricalEquivalences_rTopSpacesFiberComparison.{u}

/-- A chosen homotopy inverse to `rTopSpacesFiberComparison`. -/
def rTopSpacesFiberInverse :
    rTopSpacesFiber.{u} ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u} :=
  exists_rTopSpacesFiberInverse.choose

theorem areHomotopic_rTopSpacesFiberComparison_comp_inverse :
    AreHomotopic (rTopSpacesFiberComparison.{u} ≫ rTopSpacesFiberInverse.{u}) (𝟙 _) :=
  exists_rTopSpacesFiberInverse.choose_spec.1

theorem areHomotopic_rTopSpacesFiberInverse_comp_comparison :
    AreHomotopic (rTopSpacesFiberInverse.{u} ≫ rTopSpacesFiberComparison.{u}) (𝟙 _) :=
  exists_rTopSpacesFiberInverse.choose_spec.2

theorem categoricalEquivalences_rTopSpacesFiberInverse :
    SSet.categoricalEquivalences rTopSpacesFiberInverse.{u} := by
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}).Quasicategory :=
    (quasicategory_ulift_iff spaces.{u}).2 (quasicategory_of_isInfinityTopos isInfinityTopos_spaces)
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨rTopSpacesFiberComparison.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        areHomotopic_rTopSpacesFiberInverse_comp_comparison,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        areHomotopic_rTopSpacesFiberComparison_comp_inverse⟩

/-! ### The canonical cylinder `Δ¹ × (RTop_{/𝒮})ᵒᵖ ⟶ RTopᵒᵖ` -/

/-- The canonical evaluation map `RTop_{/𝒮} ⋆ Δ⁰ ⟶ RTop`. -/
@[expose] def rTopOverSpacesEval :
    LeanFormalizations.Quasicategories.simplicialJoin rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2}) ⟶
      (rTop.{u} : SSet.{u + 2}) :=
  (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} rTopOverSpaces.{u} (𝟙 _)).val

set_option backward.isDefEq.respectTransparency false in
theorem simplicialJoinInl_rTopOverSpacesEval :
    LeanFormalizations.Quasicategories.simplicialJoinInl rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2}) ≫
      rTopOverSpacesEval.{u} =
      rTopOverSpacesProjection.{u} := by
  have h := simplicialOvercategoryProjection_homEquiv spacesRTopPoint.{u} (𝟙 rTopOverSpaces.{u})
  rw [Category.id_comp] at h
  exact h.symm

theorem simplicialJoinInr_rTopOverSpacesEval :
    LeanFormalizations.Quasicategories.simplicialJoinInr rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2}) ≫
      rTopOverSpacesEval.{u} =
      spacesRTopPoint.{u} :=
  (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} rTopOverSpaces.{u} (𝟙 _)).property

/-- The canonical cylinder `Δ¹ × (RTop_{/𝒮})ᵒᵖ ⟶ RTopᵒᵖ`: at `0` it is constant at `𝒮`, at `1`
it is the opposite of `rTopOverSpacesProjection`, and over a vertex `q : X ⟶ 𝒮` it is `qᵒᵖ`. -/
@[expose] def rTopOverSpacesOpCylinder :
    (Δ[1] : SSet.{u + 2}) ⊗ (rTopOverSpaces.{u} : SSet.{u + 2}).op ⟶
      (rTop.{u} : SSet.{u + 2}).op :=
  cylinderToPrefixJoin rTopOverSpaces.{u}.op ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) ≫
    (LeanFormalizations.Quasicategories.simplicialJoinOpIso rTopOverSpaces.{u}
      (Δ[0] : SSet.{u + 2})).inv ≫
    SSet.opFunctor.map rTopOverSpacesEval.{u}

set_option backward.isDefEq.respectTransparency false in
/-- At `0 ∈ Δ¹`, `rTopOverSpacesOpCylinder` is constant at `𝒮`. -/
theorem leftCylinderEndpoint_zero_rTopOverSpacesOpCylinder :
    leftCylinderEndpoint 0 rTopOverSpaces.{u}.op ≫ rTopOverSpacesOpCylinder.{u} =
      SSet.const spacesRTopOpVertex.{u} := by
  unfold rTopOverSpacesOpCylinder
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    leftCylinderEndpoint_zero_cylinderToPrefixJoin]
  simp only [Category.assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
    LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
  have hInl : LeanFormalizations.Quasicategories.simplicialJoinInl
      (Δ[0] : SSet.{u + 2}).op rTopOverSpaces.{u}.op ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso rTopOverSpaces.{u}
        (Δ[0] : SSet.{u + 2})).inv =
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr
        rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2})) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2})).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr]
  rw [← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ _).inv,
    hInl, ← SSet.opFunctor.map_comp, simplicialJoinInr_rTopOverSpacesEval]
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At `1 ∈ Δ¹`, `rTopOverSpacesOpCylinder` is the opposite of `rTopOverSpacesProjection`. -/
theorem leftCylinderEndpoint_one_rTopOverSpacesOpCylinder :
    leftCylinderEndpoint 1 rTopOverSpaces.{u}.op ≫ rTopOverSpacesOpCylinder.{u} =
      SSet.opFunctor.map rTopOverSpacesProjection.{u} := by
  unfold rTopOverSpacesOpCylinder
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
    leftCylinderEndpoint_one_cylinderToPrefixJoin, Category.assoc,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.id_comp]
  have hInr : LeanFormalizations.Quasicategories.simplicialJoinInr
      (Δ[0] : SSet.{u + 2}).op rTopOverSpaces.{u}.op ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso rTopOverSpaces.{u}
        (Δ[0] : SSet.{u + 2})).inv =
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl
        rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2})) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2})).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
      LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl]
  rw [← Category.assoc, hInr, ← SSet.opFunctor.map_comp, simplicialJoinInl_rTopOverSpacesEval]

/-- The edge `X ⟶ 𝒮` in `rTop` represented by a vertex `v` of `RTop_{/𝒮}`. -/
@[expose] def overSpacesVertexEdge (v : rTopOverSpaces.{u} _⦋0⦌) :
    (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫
    (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[0] (SSet.const v)).val

set_option backward.isDefEq.respectTransparency false in
/-- Restricting `rTopOverSpacesOpCylinder` to a vertex `vᵒᵖ` yields the opposite of
`overSpacesVertexEdge v`. -/
theorem vertex_rTopOverSpacesOpCylinder (v : rTopOverSpaces.{u} _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv.symm v)) ≫
      rTopOverSpacesOpCylinder.{u} =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (overSpacesVertexEdge v) := by
  let vOp : (Δ[0] : SSet.{u + 2}) ⟶ rTopOverSpaces.{u}.op := SSet.const (opObjEquiv.symm v)
  have hvOp : vOp = (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const v) := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have hFactor : lift (𝟙 (Δ[1] : SSet.{u + 2})) (SSet.const (opObjEquiv.symm v)) =
      lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ((Δ[1] : SSet.{u + 2}) ◁ vOp) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [vOp, SSet.comp_const]
  rw [hFactor, Category.assoc]
  unfold rTopOverSpacesOpCylinder
  rw [← Category.assoc ((Δ[1] : SSet.{u + 2}) ◁ vOp),
    ← Category.assoc (((Δ[1] : SSet.{u + 2}) ◁ vOp) ≫ _),
    ← Category.assoc ((((Δ[1] : SSet.{u + 2}) ◁ vOp) ≫ _) ≫ _),
    cylinderToPrefixJoin_naturality vOp]
  simp only [Category.assoc]
  have hJoinComp : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ vOp) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ 𝟙 _) =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.const v)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (Prod.ext (by simp) (by rw [hvOp]; simp))
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 Δ[0] ×ₘ vOp)), hJoinComp, Category.assoc]
  have hOpNat : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.const v)) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso rTopOverSpaces.{u}
        (Δ[0] : SSet.{u + 2})).inv =
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso
        (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv ≫
        SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (SSet.const v ×ₘ 𝟙 Δ[0])) := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      rTopOverSpaces.{u} (Δ[0] : SSet.{u + 2})).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    have hn := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) v) (𝟙 (Δ[0] : SSet.{u + 2}))
    rw [SSet.opFunctor.map_id] at hn
    rw [hn, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (𝟙 _ ×ₘ SSet.opFunctor.map (SSet.const v))),
    hOpNat, Category.assoc, ← SSet.opFunctor.map_comp]
  have hEv : LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (SSet.const v ×ₘ 𝟙 Δ[0]) ≫ rTopOverSpacesEval.{u} =
      (simplicialOvercategoryHomEquiv spacesRTopPoint.{u} Δ[0] (SSet.const v)).val := by
    have h := simplicialOvercategoryHomEquiv_naturality spacesRTopPoint.{u}
      (SSet.const (X := (Δ[0] : SSet.{u + 2})) v) (𝟙 _)
    rw [Category.comp_id] at h
    exact h.symm
  rw [hEv]
  unfold overSpacesVertexEdge
  rw [SSet.opFunctor.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono (SSet.opFunctor.map
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom)).1
  simp only [Category.assoc, ← SSet.opFunctor.map_comp, Iso.inv_hom_id, SSet.opFunctor.map_id,
    Category.comp_id]
  let hEq : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}).op :=
    lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
      cylinderToPrefixJoin Δ[0] ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        ((stdSimplex.opIso ⦋0⦌).inv ×ₘ (stdSimplex.opIso ⦋0⦌).inv) ≫
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso
        (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv ≫
      SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).hom
  change hEq = (stdSimplex.opIso ⦋1⦌).inv
  have hpt (k : Fin 2) :
      SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k) ≫ hEq =
        SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm k) ≫
          (stdSimplex.opIso ⦋1⦌).inv := by
    fin_cases k
    · change SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ hEq = _
      have hL : SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint 0 Δ[0] := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      dsimp only [hEq]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hL,
        Category.assoc, leftCylinderEndpoint_zero_cylinderToPrefixJoin]
      simp only [Category.assoc]
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInl _ _),
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.assoc]
      have hInl : LeanFormalizations.Quasicategories.simplicialJoinInl
          (Δ[0] : SSet.{u + 2}).op (Δ[0] : SSet.{u + 2}).op ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso
            (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv =
          SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr
            (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})) := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr]
      rw [← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ _).inv,
        hInl, ← SSet.opFunctor.map_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply SSet.opObjEquiv.injective
      apply stdSimplex.ext
      intro j; fin_cases j; rfl
    · change SSet.const (X := (Δ[0] : SSet.{u + 2})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ hEq = _
      have hR : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
          lift (𝟙 (Δ[1] : SSet.{u + 2})) (stdSimplex.isTerminalObj₀.from Δ[1]) =
          leftCylinderEndpoint 1 Δ[0] := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
      dsimp only [hEq]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, hR,
        Category.assoc, leftCylinderEndpoint_one_cylinderToPrefixJoin]
      simp only [Category.assoc]
      rw [← Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinInr _ _),
        LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Category.assoc]
      have hInr : LeanFormalizations.Quasicategories.simplicialJoinInr
          (Δ[0] : SSet.{u + 2}).op (Δ[0] : SSet.{u + 2}).op ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso
            (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).inv =
          SSet.opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl
            (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})) := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
          (Δ[0] : SSet.{u + 2}) (Δ[0] : SSet.{u + 2})).hom).1
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
          LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl]
      rw [← Category.assoc _ (LeanFormalizations.Quasicategories.simplicialJoinOpIso _ _).inv,
        hInr, ← SSet.opFunctor.map_comp,
        LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective
      apply SSet.opObjEquiv.injective
      apply stdSimplex.ext
      intro j; fin_cases j; rfl
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro i
  have hconst : (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i.rev) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  have hi := congrArg (fun f : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}).op ↦
    stdSimplex.obj₀Equiv (SSet.opObjEquiv (SSet.yonedaEquiv f))) (hpt i.rev)
  rw [← hconst, ← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at hi
  fin_cases i <;> exact hi

end

end HigherToposTheory.ToposShape
