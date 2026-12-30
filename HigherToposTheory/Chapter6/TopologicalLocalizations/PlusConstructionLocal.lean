module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence
public import HigherToposTheory.Chapter6.SheafPlusUniversalProperty
import all HigherToposTheory.Chapter5.Localizations
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter6.RepresentableSubobjects
import HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter6.SheafPlusUnitLocality
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks

/-!
# The plus unit is a local equivalence (HTT Lemma 6.2.2.14)

For an ∞-Grothendieck topology `J` on a small ∞-category `C`, the unit `F → F⁺` of the
plus construction is a local equivalence for the class `coveringMonos J` of covering
sieve monomorphisms (`isLocalEquivalence_plusUnitAt`).

The plus construction and its universal property (precomposition with the unit is an
equivalence on mapping spaces into sheaves) are stated over the ambient presheaf
quasicategory. The bridge `isSheaf_of_isSiteSheaf` shows that every `coveringMonos J`-local
presheaf is local for the ambient covering monomorphisms: an ambient covering monomorphism
transports to a monomorphism into `j(c)` whose sieve contains a covering sieve, hence is
covering, and so the transported arrow lies in the strongly saturated closure of
`coveringMonos J`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding IsPullbackSquare
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

noncomputable section

/-- Represented-edge equivalence is the invertibility of postcomposition on right mapping
spaces of the opposite quasicategory. -/
theorem isEquivalenceEdge_representedEdge_iff_rightMappingSpacePostcompose
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (e : Edge x y) (z : X _⦋0⦌) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z (SSet.yonedaEquiv.symm e.edge)) ↔
      (let : X.op.Quasicategory := quasicategory_op
      IsIso (toKanHomotopyCategory.map
        (rightMappingSpacePostcompose (SSet.opObjEquiv.symm z) (opEdge e)))) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [← isIso_eHomWhiskerRight_iff_isEquivalenceEdge_representedEdge,
    ← isIso_eHomWhiskerRight_iff_op_postWhisker]
  have hop : SSet.yonedaEquiv.symm (opEdge e).edge = opEdgeMap (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, opEdgeMap, yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply,
      opEdge_edge]
  have hk := rightMappingSpacePostcompose_iff_cartesianEdgeFiberSquareTop
    (SSet.opObjEquiv.symm z) (opEdge e)
  rw [hop] at hk
  exact (isIso_postWhisker_iff_intervalTop (opEdgeMap _) (SSet.opObjEquiv.symm z)).trans hk

theorem isEquivalenceEdge_representedEdge_of_rightMappingSpacePostcompose
    {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌} (e : Edge x y) (z : X _⦋0⦌)
    (h : let : X.op.Quasicategory := quasicategory_op
      HasSimplicialHomotopyInverse
        (rightMappingSpacePostcompose (SSet.opObjEquiv.symm z) (opEdge e))) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge z (SSet.yonedaEquiv.symm e.edge)) := by
  let : X.op.Quasicategory := quasicategory_op
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (SSet.opObjEquiv.symm z)
      (SSet.opObjEquiv.symm y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (SSet.opObjEquiv.symm z)
      (SSet.opObjEquiv.symm x)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact (isEquivalenceEdge_representedEdge_iff_rightMappingSpacePostcompose e z).2
    ((isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h)

private theorem isIso_rightMappingSpaceMap_of_isIso {A B : SSet.{u}}
    (f : A ⟶ B) [IsIso f] (x y : A _⦋0⦌) :
    IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
  have h : IsPullback f f (𝟙 B) (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have pb := isPullback_rightMappingSpaceMap h x y
  have : IsIso (rightMappingSpaceMapTo (𝟙 B) (f.app _ x) (f.app _ y)
      (congrArg (fun k : A ⟶ B ↦ k.app (op ⦋0⦌) x) h.w.symm)
      (congrArg (fun k : A ⟶ B ↦ k.app (op ⦋0⦌) y) h.w.symm)) := by
    rw [rightMappingSpaceMapTo, LeanFormalizations.Quasicategories.rightMappingSpaceMap_id,
      Category.id_comp]
    infer_instance
  exact pb.isIso_fst_of_isIso

set_option backward.isDefEq.respectTransparency false in
/-- Represented-edge equivalences are invariant under isomorphisms of quasicategories. -/
theorem isEquivalenceEdge_representedEdge_iff_of_iso {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] (φ : X ≅ Y) (z : X _⦋0⦌) (f : (Δ[1] : SSet.{u}) ⟶ X) :
    IsEquivalenceEdge (LocalEquivalences.representedEdge (φ.hom.app (op ⦋0⦌) z) (f ≫ φ.hom)) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let a := X.δ 1 (SSet.yonedaEquiv f)
  let b := X.δ 0 (SSet.yonedaEquiv f)
  let e : Edge a b := Edge.mk' (SSet.yonedaEquiv f)
  have hf : f = SSet.yonedaEquiv.symm e.edge := (Equiv.symm_apply_apply SSet.yonedaEquiv f).symm
  have hfφ : f ≫ φ.hom = SSet.yonedaEquiv.symm (e.map φ.hom).edge := by
    rw [hf]; exact SSet.yonedaEquiv_symm_comp e.edge φ.hom
  rw [hfφ, isEquivalenceEdge_representedEdge_iff_rightMappingSpacePostcompose, hf,
    isEquivalenceEdge_representedEdge_iff_rightMappingSpacePostcompose]
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  let F : X.op ⟶ Y.op := SSet.opFunctor.map φ.hom
  have : IsIso F := inferInstance
  have hn := rightMappingSpacePostcompose_naturality_in_homotopyCategory F
    (SSet.opObjEquiv.symm z) (opEdge e)
  have hE : (opEdge e).map F = opEdge (e.map φ.hom) := rfl
  rw [hE] at hn
  have := isIso_rightMappingSpaceMap_of_isIso F (SSet.opObjEquiv.symm z) (SSet.opObjEquiv.symm b)
  have := isIso_rightMappingSpaceMap_of_isIso F (SSet.opObjEquiv.symm z) (SSet.opObjEquiv.symm a)
  exact (isIso_comp_left_iff _ _).symm.trans
    ((iff_of_eq (congrArg IsIso hn)).trans (isIso_comp_right_iff _ _))

/-! ### Slice vertices and their structure edges -/

private theorem overcategoryVertex_overVertexEdgeStruct' {A : SSet.{u}} (a : A _⦋0⦌)
    (x : (simplicialOvercategory (SSet.const (X := Δ[0]) a)) _⦋0⦌) :
    overcategoryVertex (overVertexEdgeStruct a x) = x := by
  apply (simplicialOvercategoryVertexEquiv (SSet.const (X := Δ[0]) a)).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (overVertexEdge a x)) = _
  rw [Equiv.symm_apply_apply, overVertexEdge, Iso.hom_inv_id_assoc]

private theorem overcategoryVertex_congr {A : SSet.{u}} {a a' d : A _⦋0⦌} (f : Edge a d)
    (f' : Edge a' d) (h : f.edge = f'.edge) : overcategoryVertex f = overcategoryVertex f' := by
  have ha : a = a' := by rw [← f.src_eq, h, f'.src_eq]
  subst ha
  rw [Edge.ext h]

private theorem overVertexEdge_pointSliceMap {C D : SSet.{v}} (F : C ⟶ D) (c : C _⦋0⦌)
    (w : (RepresentableSubobjects.pointSlice c) _⦋0⦌) :
    overVertexEdge (F.app (op ⦋0⦌) c) ((RepresentableSubobjects.pointSliceMap F c).app (op ⦋0⦌) w) =
      overVertexEdge c w ≫ F := by
  unfold overVertexEdge
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
    ← SSet.yonedaEquiv_symm_comp, RepresentableSubobjects.pointSliceMap_probe, Category.assoc]

private theorem pointSliceMap_overcategoryVertex {C D : SSet.{v}} (F : C ⟶ D) {a d : C _⦋0⦌}
    (i : Edge a d) :
    (RepresentableSubobjects.pointSliceMap F d).app (op ⦋0⦌) (overcategoryVertex i) =
      overcategoryVertex (i.map F) := by
  rw [← overcategoryVertex_overVertexEdgeStruct' _
    ((RepresentableSubobjects.pointSliceMap F d).app (op ⦋0⦌) (overcategoryVertex i))]
  apply overcategoryVertex_congr
  change SSet.yonedaEquiv (overVertexEdge _ _) = _
  rw [overVertexEdge_pointSliceMap, SSet.yonedaEquiv_comp, Edge.map_edge]
  congr 1
  exact overVertexEdgeStruct_overcategoryVertex i

set_option backward.isDefEq.respectTransparency false in
private theorem overVertexEdge_pointSliceLiftIso {A : SSet.{u}} (a : A _⦋0⦌)
    (w : (RepresentableSubobjects.pointSlice a) _⦋0⦌) :
    overVertexEdge (ULift.up.{v} a)
        ((RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom.app (op ⦋0⦌) (ULift.up w)) =
      (uliftStdIso.{u,v} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v,u}).map (overVertexEdge a w) := by
  have hy : SSet.yonedaEquiv.symm
      ((RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom.app (op ⦋0⦌) (ULift.up w)) =
      (uliftStdIso.{u,v} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{v,u}).map (SSet.yonedaEquiv.symm w) ≫
        (RepresentableSubobjects.pointSliceLiftIso.{u,v} a).hom := by
    rw [← Category.assoc, ← SSet.yonedaEquiv_symm_comp]
    congr 1
  unfold overVertexEdge
  rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val, hy,
    simplicialOvercategoryHomEquiv_naturality, CoveringSievePlus.pointSliceLift_probe,
    Functor.map_comp]
  have key : ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((uliftStdIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0])) ≫
        (CoveringSievePlus.uliftRightConeIso Δ[0]).inv =
      (uliftStdIso ⦋1⦌).inv ≫ SSet.uliftFunctor.map (simplicialJoinStdIso 0 0).inv := by
    let j := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0
    let ψ := SSet.uliftFunctor.{v,u}.map j.hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom
    apply (cancel_mono ψ).1
    have hR : ((uliftStdIso.{u,v} ⦋1⦌).inv ≫ SSet.uliftFunctor.map (simplicialJoinStdIso 0 0).inv) ≫ ψ =
        𝟙 _ := by
      change (uliftStdIso.{u,v} ⦋1⦌).inv ≫ SSet.uliftFunctor.{v,u}.map j.inv ≫
        SSet.uliftFunctor.{v,u}.map j.hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom = _
      rw [← Functor.map_comp_assoc, j.inv_hom_id]
      exact (uliftStdIso.{u,v} ⦋1⦌).inv_hom_id
    rw [hR]
    have hU (n m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) :
        SSet.uliftFunctor.{v,u}.map (stdSimplex.map f) ≫ (uliftStdIso.{u,v} ⦋m⦌).hom =
          (uliftStdIso.{u,v} ⦋n⦌).hom ≫ stdSimplex.map f := rfl
    let LJ := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{max u v}
    let jv := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{max u v} 0 0
    let inl := LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]
    let inr := LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]
    let g := (uliftStdIso.{u,v} ⦋0⦌).inv
    have hR' : ∀ k : (Δ[0] : SSet.{max u v}) ⟶ Δ[1],
        k ≫ (((simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map
          ((uliftStdIso ⦋0⦌).inv ×ₘ 𝟙 Δ[0])) ≫ (CoveringSievePlus.uliftRightConeIso Δ[0]).inv) ≫ ψ =
        k ≫ jv.inv ≫ LJ.map (g ×ₘ 𝟙 Δ[0]) ≫
          (CoveringSievePlus.uliftRightConeIso (Δ[0] : SSet.{u})).inv ≫
            SSet.uliftFunctor.{v,u}.map j.hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom := fun _ ↦ rfl
    have hb : LeanFormalizations.Quasicategories.simplicialJoinInl
        (SSet.uliftFunctor.{v,u}.obj (Δ[0] : SSet.{u})) Δ[0] ≫
          (CoveringSievePlus.uliftRightConeIso (Δ[0] : SSet.{u})).inv =
        SSet.uliftFunctor.{v,u}.map inl := by
      rw [Iso.comp_inv_eq]
      exact (CoveringSievePlus.uliftRightConeIso_base (K := (Δ[0] : SSet.{u}))).symm
    have h0 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        jv.inv ≫ LJ.map (g ×ₘ 𝟙 Δ[0]) ≫
          (CoveringSievePlus.uliftRightConeIso (Δ[0] : SSet.{u})).inv ≫
            SSet.uliftFunctor.{v,u}.map j.hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom =
        SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      have hv : (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) =
          LeanFormalizations.Quasicategories.simplicialJoinInl Δ[0] Δ[0] ≫
            jv.hom := by
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply stdSimplex.ext; intro k; fin_cases k; rfl
      have hv' : (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          inl ≫ j.hom := by
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hv, Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% (LeanFormalizations.Quasicategories.simplicialJoinInl_naturality g (𝟙 Δ[0])), reassoc_of% hb,
        ← Functor.map_comp_assoc, ← hv', ← hv]
      apply SSet.yonedaEquiv.injective
      rfl
    have h1 : SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        jv.inv ≫ LJ.map (g ×ₘ 𝟙 Δ[0]) ≫
          (CoveringSievePlus.uliftRightConeIso (Δ[0] : SSet.{u})).inv ≫
            SSet.uliftFunctor.{v,u}.map j.hom ≫ (uliftStdIso.{u,v} ⦋1⦌).hom =
        SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      have hv : (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) =
          LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] Δ[0] ≫
            jv.hom := by
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply stdSimplex.ext; intro k; fin_cases k; rfl
      have hv' : (SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) =
          inr ≫ j.hom := by
        rw [LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply stdSimplex.ext; intro k; fin_cases k; rfl
      rw [hv, Category.assoc, Iso.hom_inv_id_assoc,
        reassoc_of% (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality g (𝟙 Δ[0])),
        reassoc_of% (CoveringSievePlus.uliftRightConeIso_point (K := (Δ[0] : SSet.{u}))),
        ← Functor.map_comp_assoc, ← hv', ← hv]
      apply SSet.yonedaEquiv.injective
      rfl
    apply LeanFormalizations.Quasicategories.stdSimplex_hom_ext_on_vertices
    intro x
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (stdSimplex.obj₀Equiv.symm i),
      ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.comp_id, hR']
    congr 1
    fin_cases i
    · exact h0
    · exact h1
  exact congrArg (fun t ↦ t ≫ SSet.uliftFunctor.map _) key

set_option backward.isDefEq.respectTransparency false in
/-- The structure edge of the Yoneda image of a slice vertex is the printed Yoneda image of its
structure edge. -/
private theorem overVertexEdge_yonedaSliceVertex {C : SSet.{u}} (c : C _⦋0⦌)
    (v : (RepresentableSubobjects.pointSlice c) _⦋0⦌) :
    overVertexEdge (RepresentableSubobjects.representable.{u,u+1} c)
        (RepresentableSubobjects.yonedaSliceVertex.{u,u+1} c v) ≫
      (uliftFunctorSelfIso (printedPresheaves C)).hom =
      printedYonedaEdge (overVertexEdge c v) := by
  change overVertexEdge _ ((RepresentableSubobjects.pointSliceMap (PresheafAmbient.yoneda.{u,u+1} C)
    (ULift.up (ULift.up c))).app _ ((RepresentableSubobjects.doubleLiftSliceIso.{u,u+1} c).hom.app _
      (ULift.up (ULift.up v)))) ≫ _ = _
  rw [overVertexEdge_pointSliceMap]
  change (overVertexEdge _ ((RepresentableSubobjects.pointSliceLiftIso.{u+1,u+1}
    (C := (SSet.uliftFunctor.{u+1,u}).obj C) (ULift.up c)).hom.app _
      (ULift.up ((RepresentableSubobjects.pointSliceLiftIso.{u,u+1} c).hom.app _ (ULift.up v)))) ≫
        _) ≫ _ = _
  erw [overVertexEdge_pointSliceLiftIso, overVertexEdge_pointSliceLiftIso]
  rfl

/-- Monomorphisms are preserved by isomorphisms of quasicategories. -/
theorem isMonomorphism_map_of_isIso {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory]
    (φ : X ⟶ Y) [IsIso φ] {a d : X _⦋0⦌} (i : Edge a d) (hi : IsMonomorphism i) :
    IsMonomorphism (i.map φ) := by
  unfold IsMonomorphism at hi ⊢
  rw [isTruncatedMorphism_iff_isTruncatedObject_overcategory] at hi ⊢
  rw [← pointSliceMap_overcategoryVertex]
  let : (RepresentableSubobjects.pointSlice d).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (RepresentableSubobjects.pointSlice (φ.app (op ⦋0⦌) d)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (isTruncatedObject_iff_of_categoricalEquivalence
    (RepresentableSubobjects.categoricalEquivalences_pointSliceMap
      (categoricalEquivalences.of_isIso φ) d) _).2 hi

/-- A commuting triangle of homotopy classes of edges gives a factorization through the
`edgeOfMap` class of the second edge. -/
private theorem exists_factor_edgeOfMap {X : SSet.{v}} {a b t : X _⦋0⦌}
    (e₁ : Edge a b) (e₂ : Edge b t) (e₃ : Edge a t)
    (h : SSet.HomotopyCategory.homMk e₁ ≫ SSet.HomotopyCategory.homMk e₂ =
      SSet.HomotopyCategory.homMk e₃)
    (f g : (Δ[1] : SSet.{v}) ⟶ X) (hf : e₂.edge = SSet.yonedaEquiv f)
    (hg : e₃.edge = SSet.yonedaEquiv g) (ht : edgeTarget f = edgeTarget g) :
    ∃ k : SSet.HomotopyCategory.mk (edgeSource g) ⟶ SSet.HomotopyCategory.mk (edgeSource f),
      k ≫ SSet.HomotopyCategory.homMk (edgeOfMap f) ≫
          eqToHom (congrArg SSet.HomotopyCategory.mk ht) =
        SSet.HomotopyCategory.homMk (edgeOfMap g) := by
  have hb : edgeSource f = b := by
    have := e₂.src_eq; rw [hf] at this; exact (edge_δ_one f).symm.trans this
  have ht' : edgeTarget f = t := by
    have := e₂.tgt_eq; rw [hf] at this; exact (edge_δ_zero f).symm.trans this
  have ha : edgeSource g = a := by
    have := e₃.src_eq; rw [hg] at this; exact (edge_δ_one g).symm.trans this
  subst hb ht' ha
  have h2 : e₂ = edgeOfMap f := Edge.ext hf
  subst h2
  refine ⟨SSet.HomotopyCategory.homMk e₁, ?_⟩
  rw [reassoc_of% h]
  have h3 : ∀ (t' : X _⦋0⦌) (ht'' : edgeTarget f = t') (e₃ : Edge (edgeSource g) t'),
      e₃.edge = SSet.yonedaEquiv g →
      SSet.HomotopyCategory.homMk e₃ ≫ eqToHom (congrArg SSet.HomotopyCategory.mk
        (ht''.symm.trans ht)) = SSet.HomotopyCategory.homMk (edgeOfMap g) := by
    intro t' ht'' e₃ he
    have : t' = edgeTarget g := ht''.symm.trans ht
    subst this
    rw [eqToHom_refl, Category.comp_id]
    exact congrArg _ (Edge.ext he)
  exact h3 _ rfl e₃ hg

private theorem homMk_eq_edgeOfMap {X : SSet.{v}} {x y : X _⦋0⦌} (e : Edge x y)
    (f : (Δ[1] : SSet.{v}) ⟶ X) (hx : x = edgeSource f) (hy : edgeTarget f = y)
    (h : e.edge = SSet.yonedaEquiv f) :
    SSet.HomotopyCategory.homMk e = eqToHom (congrArg SSet.HomotopyCategory.mk hx) ≫
      SSet.HomotopyCategory.homMk (edgeOfMap f) ≫ eqToHom (congrArg SSet.HomotopyCategory.mk hy) := by
  subst hx hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg _ (Edge.ext h)

private theorem isMonomorphism_congr {X : SSet.{v}} [X.Quasicategory] {x y x' y' : X _⦋0⦌}
    (e : Edge x y) (e' : Edge x' y') (h : e.edge = e'.edge) (he : IsMonomorphism e) :
    IsMonomorphism e' := by
  have hx : x = x' := by rw [← e.src_eq, ← e'.src_eq, h]
  have hy : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  subst hx hy
  rwa [← Edge.ext h]

/-- The comparison isomorphism from the ambient presheaves to `presheaves C`. -/
private abbrev ambientIso (C : SSet.{u}) :
    PresheafAmbient.presheaves.{u,u+1} C ≅ presheaves C :=
  uliftFunctorSelfIso (printedPresheaves C)

/-- An ambient arrow, transported to `presheaves C`. -/
private abbrev transportArrow {C : SSet.{u}} {F G : (PresheafAmbient.presheaves.{u,u+1} C) _⦋0⦌}
    (i : Edge F G) : (Δ[1] : SSet.{u+1}) ⟶ presheaves C :=
  SSet.yonedaEquiv.symm i.edge ≫ (ambientIso C).hom

private theorem transportArrow_edge {C : SSet.{u}} {F G : (PresheafAmbient.presheaves.{u,u+1} C) _⦋0⦌}
    (i : Edge F G) : SSet.yonedaEquiv (transportArrow i) = (i.map (ambientIso C).hom).edge := by
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem transportArrow_target {C : SSet.{u}} {c : C _⦋0⦌}
    {F : (PresheafAmbient.presheaves.{u,u+1} C) _⦋0⦌}
    (i : Edge F (RepresentableSubobjects.representable.{u,u+1} c)) :
    edgeTarget (transportArrow i) = printedYonedaVertex c := by
  have h := (edge_δ_zero (transportArrow i)).symm
  rw [transportArrow_edge] at h
  exact h.trans ((i.map (ambientIso C).hom).tgt_eq)

private theorem isMonomorphism_transportArrow {C : SSet.{u}} {c : C _⦋0⦌}
    {F : (PresheafAmbient.presheaves.{u,u+1} C) _⦋0⦌}
    (i : Edge F (RepresentableSubobjects.representable.{u,u+1} c)) (hi : IsMonomorphism i) :
    IsMonomorphism (Edge.mk' (SSet.yonedaEquiv (transportArrow i))) :=
  isMonomorphism_congr _ _ (transportArrow_edge i).symm
    (isMonomorphism_map_of_isIso (ambientIso C).hom i hi)

set_option backward.isDefEq.respectTransparency false in
/-- The support of an ambient monomorphism is contained in the sieve of its transport. -/
private theorem support_le_sieveOfArrow {C : SSet.{u}} [C.Quasicategory] {c : C _⦋0⦌}
    {F : (PresheafAmbient.presheaves.{u,u+1} C) _⦋0⦌}
    (i : Edge F (RepresentableSubobjects.representable.{u,u+1} c)) :
    RepresentableSubobjects.support.{u,u+1} c (overcategoryVertex i) ≤
      sieveOfArrow (transportArrow i) (transportArrow_target i) := by
  intro x hx
  obtain ⟨v, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨h⟩ := hx
  let : (RepresentableSubobjects.presheafSlice.{u,u+1} c).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom h
  have tri := congrArg (SSet.mapHomotopyCategory (ambientIso C).hom).map
    (overEdge_comp_homMk (RepresentableSubobjects.representable.{u,u+1} c) e)
  simp only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk] at tri
  have hf : ((overVertexEdgeStruct _ (overcategoryVertex i)).map (ambientIso C).hom).edge =
      SSet.yonedaEquiv (transportArrow i) := by
    rw [transportArrow_edge]
    exact congrArg ((ambientIso C).hom.app (op ⦋1⦌)) (overVertexEdgeStruct_overcategoryVertex i)
  have hg : ((overVertexEdgeStruct _ (RepresentableSubobjects.yonedaSliceVertex.{u,u+1} c
      (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.objEquiv.symm v)))).map
        (ambientIso C).hom).edge = SSet.yonedaEquiv (printedYonedaEdge (overVertexEdge c v)) := by
    rw [← overVertexEdge_yonedaSliceVertex, SSet.yonedaEquiv_comp]
    rfl
  have ht : edgeTarget (transportArrow i) = edgeTarget (printedYonedaEdge (overVertexEdge c v)) := by
    rw [transportArrow_target, printedYonedaEdge_target]
    exact congrArg printedYonedaVertex (overVertexEdge_target c v).symm
  obtain ⟨k, hk⟩ := exists_factor_edgeOfMap _ _ _ tri _ _ hf hg ht
  have hs : printedYonedaVertex ((simplicialOvercategoryProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) v) =
      edgeSource (printedYonedaEdge (overVertexEdge c v)) := by
    rw [printedYonedaEdge_source]
    exact congrArg printedYonedaVertex (overVertexEdge_source c v).symm
  refine ⟨eqToHom (congrArg SSet.HomotopyCategory.mk hs) ≫ k, ?_⟩
  change _ = (printedYonedaHomotopyFunctor C).map (SSet.HomotopyCategory.homMk (overVertexEdgeStruct c v))
  rw [homMk_eq_edgeOfMap (overVertexEdgeStruct c v) (overVertexEdge c v)
      (overVertexEdge_source c v).symm (overVertexEdge_target c v) rfl,
    Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    printedYonedaHomotopyFunctor_map_edgeOfMap, ← hk]
  simp

/-- Upward closure of covering sieves. -/
theorem InfinityGrothendieckTopology.mem_sieves_of_le {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} {S R : ObjectSieve c} (hSR : S ≤ R)
    (hS : S ∈ J.sieves c) : R ∈ J.sieves c := by
  let Jh := infinityGrothendieckTopologyEquivHomotopy C J
  have h1 : (sieveEquivObjectSieve c).symm S ∈ Jh (SSet.HomotopyCategory.mk c) := by
    change sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm S) ∈ J.sieves c
    rw [OrderIso.apply_symm_apply]
    exact hS
  have h2 := Jh.superset_covering ((sieveEquivObjectSieve c).symm.monotone hSR) h1
  change sieveEquivObjectSieve c ((sieveEquivObjectSieve c).symm R) ∈ J.sieves c at h2
  rwa [OrderIso.apply_symm_apply] at h2

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

theorem isLocalEquivalence_plusUnitAt_of_bridge
    (hbridge : ∀ G, IsSiteSheaf J G → CoveringSievePlus.IsSheaf J G)
    (F : (presheaves C) _⦋0⦌) :
    LocalEquivalences.IsLocalEquivalence (coveringMonos J)
      (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J F).edge) :=
  fun G hG ↦ isEquivalenceEdge_representedEdge_of_rightMappingSpacePostcompose _ G
    (CoveringSievePlus.plusUnit_precomposition_hasSimplicialHomotopyInverse J F G
      (hbridge G hG))

set_option backward.isDefEq.respectTransparency false in
/-- Every `J`-sheaf in the sense of `coveringMonos J` is local for the ambient covering
monomorphisms used by the plus construction. -/
theorem isSheaf_of_isSiteSheaf (G : (presheaves C) _⦋0⦌) (hG : IsSiteSheaf J G) :
    CoveringSievePlus.IsSheaf J G := by
  rintro _ ⟨c, F, i, hi, rfl, hS⟩
  refine (isEquivalenceEdge_representedEdge_iff_of_iso (ambientIso C) (ULift.up G) _).1 ?_
  change IsEquivalenceEdge (LocalEquivalences.representedEdge G (transportArrow i))
  have hR : sieveOfArrow (transportArrow i) (transportArrow_target i) ∈ J.sieves c :=
    InfinityGrothendieckTopology.mem_sieves_of_le J (support_le_sieveOfArrow i) hS
  let R := sieveOfArrow (transportArrow i) (transportArrow_target i)
  have hmem : monoOfSieve R ∈ stronglySaturatedClosure.{u + 1, u} (coveringMonos J) :=
    subset_stronglySaturatedClosure _ ⟨c, R, hR, rfl⟩
  have hsieve : homotopySieveOfArrow (monoOfSieve R) (monoOfSieve_target R) =
      homotopySieveOfArrow (transportArrow i) (transportArrow_target i) :=
    (sieveEquivObjectSieve c).injective (sieveOfArrow_monoOfSieve R)
  have hu := (mem_iff_of_homotopySieve_eq (isStronglySaturated_stronglySaturatedClosure _)
    (monoOfSieve_target R) (transportArrow_target i) (isMonomorphism_monoOfSieve R)
    (isMonomorphism_transportArrow i hi) hsieve).1 hmem
  exact (isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure J _).2 hu G hG

/-- **HTT Lemma 6.2.2.14.** The unit `F → F⁺` of the plus construction is a local
equivalence for the covering monomorphisms of `J`. -/
theorem isLocalEquivalence_plusUnitAt (F : (presheaves C) _⦋0⦌) :
    LocalEquivalences.IsLocalEquivalence (coveringMonos J)
      (SSet.yonedaEquiv.symm (CoveringSievePlus.plusUnitAt J F).edge) :=
  isLocalEquivalence_plusUnitAt_of_bridge J (isSheaf_of_isSiteSheaf J) F

end

end HigherToposTheory
