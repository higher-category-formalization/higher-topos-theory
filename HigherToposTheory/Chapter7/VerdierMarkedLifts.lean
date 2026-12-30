module

public import HigherToposTheory.Chapter7.VerdierMarkedRelativeLifting
public import HigherToposTheory.Chapter7.VerdierSphereCoordinates
public import HigherToposTheory.Chapter7.LocalHornLifting
import HigherToposTheory.Chapter7.VerdierLocalHornRefinement
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Refinement of the literal marked replacement classes

The relative lift supplies preimages and detects equality while retaining
an acyclic refinement of the very same chosen mark.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (boundaryOneOfVertices boundaryOneOfVertices_face)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace HigherToposTheory.VerdierClasses

open LocalModelStructure HypercoverIndex StrictLocalLifting VerdierRelativeLifting

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {F G P Q U V : Cᵒᵖ ⥤ SSet.{u}}
  {η : F ⟶ G} {K L L' : SSet.{u}} {n : ℕ}

local instance : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
  diagramSimplicialEnrichment Cᵒᵖ

private theorem tensorRight_comp (P : Cᵒᵖ ⥤ SSet.{u}) {A B D : SSet.{u}}
    (i : A ⟶ B) (j : B ⟶ D) :
    presheafTensorMapRight P (i ≫ j) =
      presheafTensorMapRight P i ≫ presheafTensorMapRight P j :=
  CategoryTheory.Functor.map_comp ((diagramTensorBifunctor Cᵒᵖ).obj P) i j

private theorem tensorRight_left {P Q : Cᵒᵖ ⥤ SSet.{u}} (r : P ⟶ Q)
    {A B : SSet.{u}} (i : A ⟶ B) :
    presheafTensorMapRight P i ≫ presheafTensorMapLeft r B =
      presheafTensorMapLeft r A ≫ presheafTensorMapRight Q i :=
  ((diagramTensorBifunctor Cᵒᵖ).map r).naturality i

/-- The actual objectwise cotensor. -/
private abbrev cotensor (K : SSet.{u}) (F : Cᵒᵖ ⥤ SSet.{u}) :=
  ((diagramCotensorBifunctor Cᵒᵖ).obj (op K)).obj F

/-- Strict tensor families are vertices of the cotensored coefficient diagram. -/
private def transpose (P F : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :
    (presheafTensor P K ⟶ F) ≃ (P ⟶ cotensor K F) :=
  ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj K).homEquiv P F

private theorem transpose_precomp (r : P ⟶ Q) (f : presheafTensor Q K ⟶ F) :
    transpose P F K (presheafTensorMapLeft r K ≫ f) = r ≫ transpose Q F K f :=
  ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorCotensor.adj K).homEquiv_naturality_left r f

/-- The reassociation of the literal consecutive tensor parameters. -/
private def tensorAssoc (P : Cᵒᵖ ⥤ SSet.{u}) (L K : SSet.{u}) :
    presheafTensor (presheafTensor P L) K ≅ presheafTensor P (L ⊗ K) :=
  NatIso.ofComponents (fun c => α_ (P.obj c) L K) (by
    intro c d f
    exact associator_naturality (P.map f) (𝟙 L) (𝟙 K))

/-- A parameterized family into the cotensor is the original tensor family. -/
private def family (P F : Cᵒᵖ ⥤ SSet.{u}) (K L : SSet.{u}) :
    (L ⟶ simplicialPresheafMappingSpace P (cotensor K F)) ≃
      (presheafTensor P (L ⊗ K) ⟶ F) :=
  (simplicialPresheafMappingHomEquiv P (cotensor K F) L).trans <|
    (transpose (presheafTensor P L) F K).symm.trans <|
      Iso.homCongr (tensorAssoc P L K) (Iso.refl F)

private theorem family_parameter (i : L ⟶ L')
    (f : L' ⟶ simplicialPresheafMappingSpace P (cotensor K F)) :
    family P F K L (i ≫ f) =
      presheafTensorMapRight P (i ▷ K) ≫ family P F K L' f := by
  change (tensorAssoc P L K).inv ≫
      (transpose (presheafTensor P L) F K).symm
        (simplicialPresheafMappingHomEquiv P (cotensor K F) L (i ≫ f)) = _
  rw [simplicialPresheafMappingHomEquiv_parameter]
  have h (g : presheafTensor P L' ⟶ cotensor K F) :
      (transpose (presheafTensor P L) F K).symm (presheafTensorMapRight P i ≫ g) =
      presheafTensorMapLeft (presheafTensorMapRight P i) K ≫
        (transpose (presheafTensor P L') F K).symm g := by
    apply (transpose (presheafTensor P L) F K).injective
    rw [Equiv.apply_symm_apply, transpose_precomp, Equiv.apply_symm_apply]
  rw [h, ← Category.assoc]
  change _ = presheafTensorMapRight P (i ▷ K) ≫ (tensorAssoc P L' K).inv ≫ _
  rw [← Category.assoc]
  rfl

/-- The vertex of an original finite-parameter map is represented by the constant
point factor in the interval-coordinate family. -/
private theorem family_vertex (f : presheafTensor P K ⟶ F) :
    family P F K Δ[0] (SSet.yonedaEquiv.symm
      (simplicialPresheafMappingVertexEquiv P (cotensor K F) (transpose P F K f))) =
      presheafTensorMapRight P (snd Δ[0] K) ≫ f := by
  let g := transpose P F K f
  have hv : simplicialPresheafMappingHomEquiv P (cotensor K F) Δ[0]
      (SSet.yonedaEquiv.symm (simplicialPresheafMappingVertexEquiv P (cotensor K F) g)) =
        presheafTensorFst P Δ[0] ≫ g := by
    apply (simplicialPresheafMappingHomEquiv P (cotensor K F) Δ[0]).symm.injective
    rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change _ = presheafTensorMapRight P
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) ≫
        presheafTensorFst P Δ[0] ≫ g
    rw [Equiv.symm_apply_apply]
    change _ = ((diagramTensorBifunctor Cᵒᵖ).obj P).map (𝟙 _) ≫
      presheafTensorFst P Δ[0] ≫ g
    have h := CategoryTheory.Functor.map_id ((diagramTensorBifunctor Cᵒᵖ).obj P) (Δ[0] : SSet.{u})
    calc
      _ = presheafTensorFst P Δ[0] ≫ g := rfl
      _ = (𝟙 (presheafTensor P Δ[0])) ≫ presheafTensorFst P Δ[0] ≫ g :=
        (Category.id_comp _).symm
      _ = _ := congrArg (fun j : presheafTensor P Δ[0] ⟶ presheafTensor P Δ[0] =>
        j ≫ presheafTensorFst P Δ[0] ≫ g) h.symm
  change (tensorAssoc P Δ[0] K).inv ≫ (transpose _ F K).symm
    (simplicialPresheafMappingHomEquiv P (cotensor K F) Δ[0] (SSet.yonedaEquiv.symm
      (simplicialPresheafMappingVertexEquiv P (cotensor K F) g))) = _
  rw [hv, ← transpose_precomp (presheafTensorFst P Δ[0]) f, Equiv.symm_apply_apply]
  rfl

/-- The union of the two ends with the point cylinder, with its actual map to the prism. -/
private abbrev sphereBoundary (n : ℕ) :=
  CategoryTheory.Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (quotientSpherePoint.{u} n)
    (boundary.{u} 1).ι

/-- One endpoint of the cylinder over the boundary interval. -/
private def boundaryEnd (K : SSet.{u}) (i : Fin 2) : K ⟶ K ⊗ (∂Δ[1] : SSet.{u}) :=
  CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (SSet.yonedaEquiv (boundary.ι i)))

private theorem boundaryEnd_fac (K : SSet.{u}) (i : Fin 2) :
    boundaryEnd K i ≫ K ◁ (boundary.{u} 1).ι =
      if i = 0 then SSet.ι₁ else SSet.ι₀ := by
  fin_cases i
  · change boundaryEnd K (0 : Fin 2) ≫ K ◁ (boundary 1).ι = SSet.ι₁
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · change SSet.const (SSet.yonedaEquiv (boundary.ι (0 : Fin 2))) ≫ (boundary 1).ι = _
      rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, boundary.ι_ι,
        stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const, SSet.ι₁_snd]
  · change boundaryEnd K (1 : Fin 2) ≫ K ◁ (boundary 1).ι = SSet.ι₀
    apply CartesianMonoidalCategory.hom_ext
    · rfl
    · change SSet.const (SSet.yonedaEquiv (boundary.ι (1 : Fin 2))) ≫ (boundary 1).ι = _
      rw [SSet.const_comp, ← SSet.yonedaEquiv_comp, boundary.ι_ι,
        stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const, SSet.ι₀_snd]

/-- The exact original boundary required for the injectivity step. -/
private structure PrescribedSphereBoundary (q : U ⟶ V) (v : V ⟶ F)
    (f g : SphereMaps n q v) where
  top : presheafTensor U (sphereBoundary.{u} n).pt ⟶ F
  initial : presheafTensorMapRight U
      (boundaryEnd (QuotientSphere n) 1 ≫ (sphereBoundary n).inl) ≫ top = f.val
  terminal : presheafTensorMapRight U
      (boundaryEnd (QuotientSphere n) 0 ≫ (sphereBoundary n).inl) ≫ top = g.val
  fixed : presheafTensorMapRight U (sphereBoundary n).inr ≫ top =
      presheafTensorMapRight U (fst Δ[0] Δ[1]) ≫ pulledPoint q v

/-- The lift of the actual prescribed boundary is a sphere homotopy over the composite mark. -/
private theorem sphereRel_of_prescribedSphereLift {W : Cᵒᵖ ⥤ SSet.{u}} (r : W ⟶ U)
    {q : U ⟶ V} {v : V ⟶ F} {f g : SphereMaps n q v}
    (top : PrescribedSphereBoundary q v f g)
    (H : presheafTensor W (QuotientSphere.{u} n ⊗ Δ[1]) ⟶ F)
    (hH : presheafTensorMapRight W (sphereBoundary n).ι ≫ H =
      presheafTensorMapLeft r (sphereBoundary n).pt ≫ top.top) :
    SphereRel (precompSphere r f) (precompSphere r g) := by
  let B := sphereBoundary.{u} n
  have face {L : SSet.{u}} (j : L ⟶ B.pt) {z : presheafTensor U L ⟶ F}
      (hz : presheafTensorMapRight U j ≫ top.top = z) :
      presheafTensorMapRight W (j ≫ B.ι) ≫ H = presheafTensorMapLeft r L ≫ z := by
    rw [tensorRight_comp, Category.assoc, hH, ← Category.assoc, tensorRight_left,
      Category.assoc, hz]
  have e₀ : (boundaryEnd (QuotientSphere n) 1 ≫ B.inl) ≫ B.ι = SSet.ι₀ := by
    rw [Category.assoc, CategoryTheory.Functor.PushoutObjObj.inl_ι]
    exact (boundaryEnd_fac _ _).trans (ite_eq_right (by decide))
  have e₁ : (boundaryEnd (QuotientSphere n) 0 ≫ B.inl) ≫ B.ι = SSet.ι₁ := by
    rw [Category.assoc, CategoryTheory.Functor.PushoutObjObj.inl_ι]
    exact (boundaryEnd_fac _ _).trans (ite_eq_left rfl)
  have eK : B.inr ≫ B.ι = quotientSpherePoint n ▷ Δ[1] := B.inr_ι
  refine ⟨H, ?_, ?_, ?_⟩
  · exact e₀ ▸ face _ top.initial
  · exact e₁ ▸ face _ top.terminal
  · rw [← eK, face B.inr top.fixed]
    apply NatTrans.ext
    funext c
    ext m z
    rfl

private abbrev B : SSet.{u} := ∂Δ[1]

private theorem epi_tensorRight_snd (P : Cᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :
    Epi (presheafTensorMapRight P (snd (Δ[0] : SSet.{u}) K)) := by
  let s : K ⟶ Δ[0] ⊗ K := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  have hs : presheafTensorMapRight P s ≫ presheafTensorMapRight P (snd Δ[0] K) =
      𝟙 (presheafTensor P K) := by
    rw [← tensorRight_comp, lift_snd]
    exact CategoryTheory.Functor.map_id ((diagramTensorBifunctor Cᵒᵖ).obj P) K
  exact epi_of_epi_fac hs

private theorem boundary_swap (K : SSet.{u}) (i : Fin 2) :
    snd Δ[0] K ≫ boundaryEnd K i ≫ (β_ K B.{u}).hom = boundary.ι i ▷ K := by
  apply CartesianMonoidalCategory.hom_ext
  · change snd Δ[0] K ≫ SSet.const (SSet.yonedaEquiv (boundary.ι i)) =
      fst Δ[0] K ≫ boundary.ι i
    have h' := Equiv.symm_apply_apply (SSet.yonedaEquiv (n := ⦋0⦌)) (boundary.ι i)
    rw [SSet.yonedaEquiv_symm_zero] at h'
    exact (SSet.comp_const _ _).symm.trans (congrArg (fst Δ[0] K ≫ ·) h')
  · rfl

private theorem boundary_unswap (K : SSet.{u}) (i : Fin 2) :
    (boundary.ι i ▷ K) ≫ (β_ K B.{u}).inv = snd Δ[0] K ≫ boundaryEnd K i := by
  rw [← boundary_swap]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem tensorBoundary_ext {K : SSet.{u}} {f g : presheafTensor P (K ⊗ B.{u}) ⟶ F}
    (h : ∀ i : Fin 2, presheafTensorMapRight P (boundaryEnd K i) ≫ f =
      presheafTensorMapRight P (boundaryEnd K i) ≫ g) : f = g := by
  let e := (β_ K B.{u})
  let T := (diagramTensorBifunctor Cᵒᵖ).obj P
  apply (cancel_epi (T.mapIso e).inv).1
  change presheafTensorMapRight P e.inv ≫ f = presheafTensorMapRight P e.inv ≫ g
  apply (family P F K B).symm.injective
  apply boundary.hom_ext
  intro i
  apply (family P F K Δ[0]).injective
  simp only [family_parameter, Equiv.apply_symm_apply, ← Category.assoc, ← tensorRight_comp]
  change presheafTensorMapRight P ((boundary.ι i ▷ K) ≫ (β_ K B.{u}).inv) ≫ f =
    presheafTensorMapRight P ((boundary.ι i ▷ K) ≫ (β_ K B.{u}).inv) ≫ g
  rw [boundary_unswap, tensorRight_comp, Category.assoc, Category.assoc, h]

private theorem boundaryEnd_naturality {K L : SSet.{u}} (k : K ⟶ L) (i : Fin 2) :
    boundaryEnd K i ≫ k ▷ B.{u} = k ≫ boundaryEnd L i := rfl

private theorem sphereBoundary_ends {K : SSet.{u}} (f g : presheafTensor P K ⟶ F) :
    ∃ e : presheafTensor P (K ⊗ B.{u}) ⟶ F,
      presheafTensorMapRight P (boundaryEnd K 1) ≫ e = f ∧
      presheafTensorMapRight P (boundaryEnd K 0) ≫ e = g := by
  let v (h : presheafTensor P K ⟶ F) :=
    simplicialPresheafMappingVertexEquiv P (cotensor K F) (transpose P F K h)
  let t := boundaryOneOfVertices (v f) (v g)
  let e := presheafTensorMapRight P (β_ K B.{u}).hom ≫ family P F K B t
  have face (i : Fin 2) (h : presheafTensor P K ⟶ F)
      (hh : boundary.ι i ≫ t = SSet.yonedaEquiv.symm (v h)) :
      presheafTensorMapRight P (boundaryEnd K i) ≫ e = h := by
    let := epi_tensorRight_snd P K
    apply (cancel_epi (presheafTensorMapRight P (snd (Δ[0] : SSet.{u}) K))).1
    change presheafTensorMapRight P (snd Δ[0] K) ≫
        presheafTensorMapRight P (boundaryEnd K i) ≫
          presheafTensorMapRight P (β_ K B.{u}).hom ≫ family P F K B t = _
    simp only [← Category.assoc, ← tensorRight_comp]
    simp only [Category.assoc, boundary_swap, ← family_parameter, hh]
    exact family_vertex h
  refine ⟨e, face 1 f ?_, face 0 g ?_⟩
  · simpa only [t, Equiv.apply_symm_apply, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      (boundaryOneOfVertices_face (SSet.yonedaEquiv.symm (v f))
        (SSet.yonedaEquiv.symm (v g)) (1 : Fin 2))
  · simpa only [t, Equiv.apply_symm_apply, ite_true] using
      (boundaryOneOfVertices_face (SSet.yonedaEquiv.symm (v f))
        (SSet.yonedaEquiv.symm (v g)) (0 : Fin 2))

/-- The two original maps agree with the point cylinder on its two ends, so their
prescribed boundary exists on the original pushout product. -/
private theorem exists_prescribedSphereBoundary {q : U ⟶ V} {v : V ⟶ F}
    (f g : SphereMaps n q v) : Nonempty (PrescribedSphereBoundary q v f g) := by
  let P := U
  let K := QuotientSphere.{u} n
  let k := quotientSpherePoint.{u} n
  let T := (diagramTensorBifunctor Cᵒᵖ).obj P
  let : T.IsLeftAdjoint := ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj P).isLeftAdjoint
  let box := sphereBoundary.{u} n
  let side := presheafTensorMapRight P (fst Δ[0] Δ[1]) ≫ pulledPoint q v
  obtain ⟨e, h₀, h₁⟩ := sphereBoundary_ends f.val g.val
  have hfg : presheafTensorMapRight P (k ▷ B.{u}) ≫ e =
      presheafTensorMapRight P (Δ[0] ◁ (boundary.{u} 1).ι) ≫ side := by
    apply tensorBoundary_ext
    intro i
    have h : (boundaryEnd (Δ[0] : SSet.{u}) i ≫ Δ[0] ◁ (boundary.{u} 1).ι) ≫
        fst Δ[0] Δ[1] = 𝟙 _ := rfl
    rw [← Category.assoc, ← tensorRight_comp, boundaryEnd_naturality, tensorRight_comp,
      Category.assoc]
    conv_rhs =>
      change presheafTensorMapRight P (boundaryEnd (Δ[0] : SSet.{u}) i) ≫
        presheafTensorMapRight P (Δ[0] ◁ (boundary.{u} 1).ι) ≫
          presheafTensorMapRight P (fst Δ[0] Δ[1]) ≫ pulledPoint q v
      rw [← Category.assoc, ← tensorRight_comp, ← Category.assoc, ← tensorRight_comp, h]
      exact (congrArg (fun z : presheafTensor P Δ[0] ⟶ presheafTensor P Δ[0] =>
        z ≫ pulledPoint q v) (CategoryTheory.Functor.map_id T (Δ[0] : SSet.{u}))).trans
          (Category.id_comp _)
    fin_cases i
    · exact (congrArg (presheafTensorMapRight P k ≫ ·) h₁).trans g.property
    · exact (congrArg (presheafTensorMapRight P k ≫ ·) h₀).trans f.property
  let hp := box.isPushout.map T
  let top := hp.desc e side hfg
  have topEnds : presheafTensorMapRight P box.inl ≫ top = e := hp.inl_desc ..
  refine ⟨⟨top, ?_, ?_, hp.inr_desc ..⟩⟩
  · rw [tensorRight_comp, Category.assoc, topEnds]
    exact h₀
  · rw [tensorRight_comp, Category.assoc, topEnds]
    exact h₁

/-- The original based homotopy gives a square with the actual prescribed boundary. -/
private theorem exists_prescribedSphereSquare {q : U ⟶ V} {v : V ⟶ F}
    (f g : SphereMaps n q v) (H : SphereRel (postSphere f η) (postSphere g η)) :
    ∃ (top : PrescribedSphereBoundary q v f g)
      (bot : presheafTensor U (QuotientSphere.{u} n ⊗ Δ[1]) ⟶ G),
      top.top ≫ η = presheafTensorMapRight U (sphereBoundary n).ι ≫ bot := by
  obtain ⟨top⟩ := exists_prescribedSphereBoundary f g
  obtain ⟨bot, h₀, h₁, hK⟩ := H
  let P := U
  let T := (diagramTensorBifunctor Cᵒᵖ).obj P
  let : T.IsLeftAdjoint := ((diagramSimplicialTensorCotensor Cᵒᵖ).tensorHom.adj P).isLeftAdjoint
  let box := sphereBoundary.{u} n
  have sq : top.top ≫ η = presheafTensorMapRight P box.ι ≫ bot := by
    apply (box.isPushout.map T).hom_ext
    · apply tensorBoundary_ext
      intro i
      rw [← Category.assoc, ← Category.assoc, ← tensorRight_comp]
      conv_rhs =>
        rw [← Category.assoc, ← tensorRight_comp, ← Category.assoc, ← tensorRight_comp,
          Category.assoc, CategoryTheory.Functor.PushoutObjObj.inl_ι]
        change presheafTensorMapRight P
          (boundaryEnd (QuotientSphere n) i ≫ (QuotientSphere n ◁ (boundary 1).ι)) ≫ bot
        rw [boundaryEnd_fac]
      fin_cases i
      · change (presheafTensorMapRight P
          (boundaryEnd (QuotientSphere n) 0 ≫ box.inl) ≫ top.top) ≫ η = _
        rw [top.terminal]
        exact h₁.symm
      · change (presheafTensorMapRight P
          (boundaryEnd (QuotientSphere n) 1 ≫ box.inl) ≫ top.top) ≫ η = _
        rw [top.initial]
        exact h₀.symm
    · change presheafTensorMapRight P box.inr ≫ top.top ≫ η =
        presheafTensorMapRight P box.inr ≫ presheafTensorMapRight P box.ι ≫ bot
      rw [← Category.assoc, top.fixed]
      conv_rhs =>
        rw [← Category.assoc, ← tensorRight_comp, CategoryTheory.Functor.PushoutObjObj.inr_ι]
      have hbase : pulledPoint q v ≫ η = pulledPoint q (v ≫ η) := by
        simp only [pulledPoint, Category.assoc]
      rw [Category.assoc, hbase]
      exact hK.symm
  exact ⟨top, bot, sq⟩



section Marked

variable {J : GrothendieckTopology C} {X : C} {A : ObjectClass J X}
  {V : Index A} {v : V.obj.left ⟶ F}

private abbrev refinedMark (a : Marked V) {w : Index A} (r : w ⟶ a.obj.left)
    (hr : StrictLocalAcyclic J r.hom.left) : Marked V :=
  marked (r ≫ mark a) (hr.comp a.property)

private def refinedArrow (a : Marked V) {w : Index A} (r : w ⟶ a.obj.left)
    (hr : StrictLocalAcyclic J r.hom.left) : refinedMark a r hr ⟶ a :=
  ObjectProperty.homMk (Over.homMk r rfl)

private theorem refinedArrow_pullback (a : Marked V) {w : Index A} (r : w ⟶ a.obj.left)
    (hr : StrictLocalAcyclic J r.hom.left) {v : V.obj.left ⟶ F}
    (x : SphereMaps n (mark a).hom.left v) :
    markedPullback (refinedArrow a r hr) x = precompSphere r.hom.left x := by
  apply Subtype.ext
  exact markedPullback_val _ _

private theorem markedReplacement_surj_refine_of_strictPathTarget
    (hη : StrictLocalAcyclic J (pathTarget η)) (a : Marked V)
    (y : SphereClasses n (mark a).hom.left (v ≫ η)) :
    ∃ (b : Marked V) (r : b ⟶ a) (x : SphereClasses n (mark b).hom.left v),
      (markedReplacement η).app (op b) x = (markedSource V n (v ≫ η)).map r.op y := by
  obtain ⟨g, rfl⟩ := Quot.mk_surjective y
  let k := quotientSpherePoint.{u} n
  have sq : pulledPoint (mark a).hom.left v ≫ η = presheafTensorMapRight a.obj.left.obj.left k ≫ g.val :=
    g.property.symm
  obtain ⟨w, r, f, H, hr, hf, h₀, h₁, hp⟩ :=
    exists_acyclic_relativeLift_of_strictPathTarget hη k (pulledPoint (mark a).hom.left v) g.val sq
  have hpoint : presheafTensorMapLeft r.hom.left Δ[0] ≫ pulledPoint (mark a).hom.left v =
      pulledPoint (r ≫ mark a).hom.left v := by
    apply NatTrans.ext
    funext c
    ext m z
    rfl
  let f' : SphereMaps n (r ≫ mark a).hom.left v := ⟨f, hf.trans hpoint⟩
  refine ⟨refinedMark a r hr, refinedArrow a r hr, Quot.mk _ f', ?_⟩
  rw [markedReplacement_app_mk, markedSource_map_mk, refinedArrow_pullback]
  apply Quot.sound
  let T := (diagramTensorBifunctor Cᵒᵖ).obj w.obj.left
  refine ⟨presheafTensorMapRight w.obj.left (prism k) ≫ H, ?_, ?_, ?_⟩
  · change T.map SSet.ι₀ ≫ T.map (prism k) ≫ H = _
    rw [← Category.assoc, ← T.map_comp]
    exact h₀
  · change T.map SSet.ι₁ ≫ T.map (prism k) ≫ H = _
    rw [← Category.assoc, ← T.map_comp]
    exact h₁
  · change T.map (k ▷ Δ[1]) ≫ T.map (prism k) ≫ H = _
    rw [← Category.assoc, ← T.map_comp, prism_fixedSide, T.map_comp, Category.assoc, hp,
      ← Category.assoc (presheafTensorMapLeft r.hom.left Δ[0]), hpoint]
    rfl

/-- Surjectivity up to strict marked refinement for a local equivalence
between locally fibrant coefficients. The sphere and its fixed point are
postcomposed with the original replacement map. -/
theorem markedReplacement_surj_refine_of_locallyFibrant
    (hη : IsLocalEquivalence J η) (hF : LocalHornLifts J (Limits.terminal.from F))
    (hG : LocalHornLifts J (Limits.terminal.from G)) (a : Marked V)
    (y : SphereClasses n (mark a).hom.left (v ≫ η)) :
    ∃ (b : Marked V) (r : b ⟶ a) (x : SphereClasses n (mark b).hom.left v),
      (markedReplacement η).app (op b) x = (markedSource V n (v ≫ η)).map r.op y :=
  markedReplacement_surj_refine_of_strictPathTarget
    (strictLocalAcyclic_pathTarget_of_locallyFibrant J η hF hG hη) a y

/-- Lift a localized class along its actual replacement, with a strict marked
refinement of the original stage. -/
theorem markedReplacement_surj_refine
    (hη : IsLocalEquivalence J η) (hF : ∀ T, (F.obj T).KanComplex)
    (hG : ∀ T, (G.obj T).KanComplex) (a : Marked V)
    (y : SphereClasses n (mark a).hom.left (v ≫ η)) :
    ∃ (b : Marked V) (r : b ⟶ a) (x : SphereClasses n (mark b).hom.left v),
      (markedReplacement η).app (op b) x = (markedSource V n (v ≫ η)).map r.op y :=
  markedReplacement_surj_refine_of_strictPathTarget (strictLocalAcyclic_pathTarget J η hF hG hη) a y

private theorem markedSphereRel_refine_of_strictPathTarget
    (hη : StrictLocalAcyclic J (pathTarget η)) (a : Marked V)
    (f g : SphereMaps n (mark a).hom.left v)
    (h : SphereRel (postSphere f η) (postSphere g η)) :
    ∃ (b : Marked V) (r : b ⟶ a), SphereRel (markedPullback r f) (markedPullback r g) := by
  obtain ⟨top, bot, sq⟩ := exists_prescribedSphereSquare f g h
  let B := sphereBoundary.{u} n
  let : Mono B.ι := SSet.mono_pushoutProduct B
  let : (((curriedTensor SSet.{u}).obj (QuotientSphere.{u} n)).obj Δ[1]).Finite :=
    inferInstanceAs ((QuotientSphere.{u} n ⊗ (Δ[1] : SSet.{u})).Finite)
  obtain ⟨w, r, H, _, hr, hl, _, _, _⟩ :=
    exists_acyclic_relativeLift_of_strictPathTarget hη B.ι top.top bot sq
  refine ⟨refinedMark a r hr, refinedArrow a r hr, ?_⟩
  rw [refinedArrow_pullback, refinedArrow_pullback]
  exact sphereRel_of_prescribedSphereLift r.hom.left top H hl

/-- A fixed-side homotopy between the postcomposed spheres lifts along a local
equivalence of locally fibrant coefficients after an acyclic marked refinement.
The lifted cylinder has the restrictions of the original spheres as its two
endpoints and fixes the restriction of the original point. -/
theorem markedSphereRel_refine_of_locallyFibrant
    (hη : IsLocalEquivalence J η) (hF : LocalHornLifts J (Limits.terminal.from F))
    (hG : LocalHornLifts J (Limits.terminal.from G)) (a : Marked V)
    (f g : SphereMaps n (mark a).hom.left v)
    (h : SphereRel (postSphere f η) (postSphere g η)) :
    ∃ (b : Marked V) (r : b ⟶ a), SphereRel (markedPullback r f) (markedPullback r g) :=
  markedSphereRel_refine_of_strictPathTarget
    (strictLocalAcyclic_pathTarget_of_locallyFibrant J η hF hG hη) a f g h

/-- An equality of the actual replacement classes gives a fixed-side sphere
homotopy and hence equality after an actual strict marked refinement. -/
theorem markedReplacement_inj_refine
    (hη : IsLocalEquivalence J η) (hF : ∀ T, (F.obj T).KanComplex)
    (hG : ∀ T, (G.obj T).KanComplex) (a : Marked V)
    [(simplicialPresheafMappingSpace a.obj.left.obj.left G).KanComplex]
    (x y : SphereClasses n (mark a).hom.left v)
    (h : (markedReplacement η).app (op a) x = (markedReplacement η).app (op a) y) :
    ∃ (b : Marked V) (r : b ⟶ a), (markedSource V n v).map r.op x =
      (markedSource V n v).map r.op y := by
  obtain ⟨f, rfl⟩ := Quot.mk_surjective x
  obtain ⟨g, rfl⟩ := Quot.mk_surjective y
  change Quot.mk SphereRel (postSphere f η) = Quot.mk SphereRel (postSphere g η) at h
  obtain ⟨b, r, hr⟩ := markedSphereRel_refine_of_strictPathTarget
    (strictLocalAcyclic_pathTarget J η hF hG hη) a f g (sphereRel_of_class_eq h)
  refine ⟨b, r, ?_⟩
  rw [markedSource_map_mk, markedSource_map_mk]
  exact Quot.sound hr


end Marked

end

end HigherToposTheory.VerdierClasses
