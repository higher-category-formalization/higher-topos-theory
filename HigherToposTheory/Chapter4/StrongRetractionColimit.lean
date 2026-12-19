module

public import HigherToposTheory.Chapter4.Idempotents
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter1.SliceNerve
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter1.SliceNerve
import all HigherToposTheory.Chapter2.InitialFinalObjects
import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter2.OvercategoryChange
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
import all LeanFormalizations.Quasicategories.PointUndercategoryInitial
import all LeanFormalizations.Quasicategories.JoinExtensions
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# The left Kan extension of a strong retraction diagram

The pointwise colimits of HTT Proposition 4.4.5.12
(April 9, 2017, printed p. 307,
[PDF p. 325](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=325)).

The two vertical maps in the source's comparison square are the ordinary nerve
overcategory projection at `Y` and its pullback along `Idem ⟶ Idem⁺`. Both are
isomorphisms since `Y` is terminal in the walking retract. The canonical cone
restricts to the identity edge at that terminal point, so cofinality of the
terminal point shows that every image of the cone is colimiting. Cofinality of
`Idem ⟶ Idem⁺` then gives the corresponding colimit on the relative slice.
At `X`, the relative slice is the overcategory of the unique object of
`Idem`. Restricting its evaluation cone along the terminal identity arrow
gives the constant cone at `X`. Together these evaluation cones give the left
Kan extension in the sense of Definition 4.3.2.2.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (Idem WalkingIdempotent WalkingIdempotentEnd)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

namespace WalkingRetract

/-- The retract object `Y` is terminal in the walking retract. -/
def isTerminalY : IsTerminal.{u} (Y : WalkingRetract) :=
  IsTerminal.ofUniqueHom
    (fun a ↦ by
      cases a
      · exact r.{u}
      · exact 𝟙 Y)
    (fun a f ↦ by
      cases a
      · exact hom_X_Y f
      · exact hom_Y_Y f)

end WalkingRetract

private theorem nerveOvercategoryIso_projection_app {D : Type u} [Category.{v} D] (y : D)
    (n : ℕ) (x : (simplicialOvercategory (nervePoint y)).obj (op ⦋n⦌)) :
    ((nerveOvercategoryIso D y).hom.app (op ⦋n⦌) x :
      ComposableArrows (Over y) n) ⋙ Over.forget y =
      (simplicialOvercategoryProjection (nervePoint y)).app (op ⦋n⦌) x := by
  let σ : (Δ[n] : SSet.{max u v}) ⟶ simplicialOvercategory (nervePoint y) :=
    SSet.yonedaEquiv.symm x
  let g := (simplicialOvercategorySimplexEquiv (nervePoint y) ⦋n⦌ x).val
  have h := nerveOvercategoryIso_hom_app_forget y n x
  have hπ := congrArg SSet.yonedaEquiv
    (simplicialOvercategoryProjection_homEquiv (nervePoint y) σ)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryStdHomEquiv,
    Equiv.trans_apply, Equiv.apply_symm_apply] at hπ
  change _ = SSet.yonedaEquiv (simplicialJoinInl Δ[n] Δ[0] ≫ g) at hπ
  rw [h, hπ, SSet.yonedaEquiv_naturality]
  rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]

private theorem bijective_overForget_chain {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) (n : ℕ) : Function.Bijective
      (fun σ : ComposableArrows (Over y) n ↦ σ ⋙ Over.forget y) := by
  let F := Over.forget y
  let G := (Over.equivalenceOfIsTerminal hy).inverse
  have canonical (a : Over y) : G.obj (F.obj a) = a := by
    change Over.mk (hy.from a.left) = a
    rw [hy.hom_ext (hy.from a.left) a.hom]
    obtain ⟨left, right, h⟩ := a
    cases right
    rfl
  refine ⟨?_, fun σ ↦ ⟨σ ⋙ G, rfl⟩⟩
  intro σ τ e
  have eqG (γ : ComposableArrows (Over y) n) : (γ ⋙ F) ⋙ G = γ := by
    refine CategoryTheory.Functor.ext (fun j ↦ canonical (γ.obj j)) (fun i j f ↦ ?_)
    apply Over.OverMorphism.ext
    change F.map (G.map (F.map (γ.map f))) =
      F.map (eqToHom _ ≫ γ.map f ≫ eqToHom _)
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    have transport (a : Over y) :
        eqToHom (congrArg F.obj (canonical a)) = 𝟙 (F.obj a) := rfl
    have transportSymm (a : Over y) :
        eqToHom (congrArg F.obj (canonical a).symm) = 𝟙 (F.obj a) := rfl
    rw [transport, transportSymm]
    change F.map (γ.map f) = 𝟙 _ ≫ F.map (γ.map f) ≫ 𝟙 _
    simp
  change σ ⋙ F = τ ⋙ F at e
  rw [← eqG σ, ← eqG τ, e]

/-- The projection of the actual overcategory of the nerve at a terminal object
is an isomorphism. Each chain extends uniquely by its arrow to that object. -/
theorem isIso_simplicialOvercategoryProjection_nerve_of_isTerminal
    {D : Type u} [Category.{v} D] {y : D} (hy : IsTerminal y) :
    IsIso (simplicialOvercategoryProjection (nervePoint y)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  induction d using Opposite.rec with
  | op d =>
    obtain ⟨n⟩ := d
    rw [isIso_iff_bijective]
    change Function.Bijective (fun x : (simplicialOvercategory (nervePoint y)).obj
      (op ⦋n⦌) ↦ (simplicialOvercategoryProjection (nervePoint y)).app (op ⦋n⦌) x)
    simp only [← nerveOvercategoryIso_projection_app]
    exact (bijective_overForget_chain hy n).comp
      ((isIso_iff_bijective _).1
        (inferInstance : IsIso ((nerveOvercategoryIso D y).hom.app (op ⦋n⦌))))

private theorem isColimitDiagram_constPoint {C : SSet.{u}} [C.Quasicategory]
    (c : C _⦋0⦌) :
    IsColimitDiagram (SSet.const c : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C) := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let g : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ C := SSet.const c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨g, SSet.comp_const _ _⟩
  have hp : IsInfinityColimit p v := by
    rw [isInfinityColimit_iff_isColimitCocone]
    have hv : (simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) v =
        LeanFormalizations.Quasicategories.pointUndercategoryIdentity c := by
      change v = _
      apply Under.UnderMorphism.ext
      rw [show v = SSet.yonedaEquiv ((simplicialUndercategoryHomEquiv p Δ[0]).symm
        ⟨g, SSet.comp_const _ _⟩) from simplicialUndercategoryVertexEquiv_symm_apply _ _]
      rw [← simplicialUndercategoryHomEquiv_stdSimplex_right, Equiv.apply_symm_apply]
      rfl
    rw [hv]
    exact LeanFormalizations.Quasicategories.isInitial_pointUndercategoryIdentity c
  rw [isInfinityColimit_iff_isColimitDiagram] at hp
  simpa only [v, Equiv.apply_symm_apply] using hp

private def terminalNerveCone {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) : simplicialJoin (nerve D) (Δ[0] : SSet.{max u v}) ⟶ nerve D :=
  letI := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal hy
  (simplicialOvercategoryHomEquiv (nervePoint y) (nerve D)
    (inv (simplicialOvercategoryProjection (nervePoint y)))).val

private theorem terminalNerveCone_inl {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) : simplicialJoinInl _ Δ[0] ≫ terminalNerveCone hy = 𝟙 (nerve D) := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal hy
  rw [terminalNerveCone, ← simplicialOvercategoryProjection_homEquiv, IsIso.inv_hom_id]

private theorem terminalNerveCone_inr {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) :
    simplicialJoinInr _ Δ[0] ≫ terminalNerveCone hy = nervePoint y :=
  (simplicialOvercategoryHomEquiv _ _ _).property

private theorem nervePoint_eq_const {D : Type u} [Category.{v} D] (y : D) :
    nervePoint y = SSet.const (nerveVertex y) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  exact Equiv.apply_symm_apply _ _

private theorem terminalNerveCone_restrict_point {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) :
    simplicialJoinBifunctor.map (nervePoint y ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) ≫ terminalNerveCone hy =
      SSet.const (nerveVertex y) := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal hy
  let p := nervePoint y
  let π := simplicialOvercategoryProjection p
  let g : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[0] ⟶ nerve D :=
    SSet.const (nerveVertex y)
  let e := simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{max u v})
  have hbase : simplicialJoinInl _ Δ[0] ≫ g = p := by
    exact (SSet.comp_const _ _).trans (nervePoint_eq_const y).symm
  have hcone : simplicialJoinInr _ Δ[0] ≫ g = p := by
    exact (SSet.comp_const _ _).trans (nervePoint_eq_const y).symm
  have hproj : e.symm ⟨g, hcone⟩ ≫ π = p := by
    rw [simplicialOvercategoryProjection_homEquiv]
    change _ ≫ (e (e.symm ⟨g, hcone⟩)).val = _
    rw [Equiv.apply_symm_apply]
    exact hbase
  have he : p ≫ inv π = e.symm ⟨g, hcone⟩ := by
    apply (cancel_mono π).1
    rw [hproj, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [terminalNerveCone, ← simplicialOvercategoryHomEquiv_naturality, he]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g, hcone⟩)

private theorem isColimitDiagram_terminalNerveCone {D : Type u} [Category.{v} D] {y : D}
    (hy : IsTerminal y) {C : SSet.{max u v}} [C.Quasicategory] (F : nerve D ⟶ C) :
    IsColimitDiagram (terminalNerveCone hy ≫ F) := by
  have h : IsCofinal (nervePoint y) := by
    rw [nervePoint_eq_const]
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal y).2 ⟨hy⟩).rightAnodyneExtensions_point)
  apply (isColimitDiagram_restrict_iff h _).2
  rw [← Category.assoc, terminalNerveCone_restrict_point, SSet.const_comp]
  exact isColimitDiagram_constPoint _

/-- The canonical cone on the walking idempotent in the walking retract.
It is the restriction of the actual overcategory evaluation cone at `Y`
along the inclusion of `Idem`. -/
def strongRetractionCone : simplicialJoin (Idem : SSet.{u}) Δ[0] ⟶ IdemPlus.{u} :=
  simplicialJoinBifunctor.map (idemToIdemPlus.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    terminalNerveCone WalkingRetract.isTerminalY.{u}

/-- The base of the canonical cone is the given inclusion of the walking idempotent. -/
@[reassoc (attr := simp)]
theorem strongRetractionCone_inl :
    simplicialJoinInl (Idem : SSet.{u}) Δ[0] ≫ strongRetractionCone = idemToIdemPlus := by
  rw [strongRetractionCone, ← Category.assoc,
    simplicialJoinInl_naturality (idemToIdemPlus.{u}) (𝟙 (Δ[0] : SSet.{u}))]
  rw [Category.assoc, terminalNerveCone_inl WalkingRetract.isTerminalY.{u}, Category.comp_id]

/-- The cone point is the retract vertex `Y`. -/
@[reassoc (attr := simp)]
theorem strongRetractionCone_inr :
    simplicialJoinInr (Idem : SSet.{u}) Δ[0] ≫ strongRetractionCone =
      SSet.const (nerveVertex WalkingRetract.Y) := by
  rw [strongRetractionCone, ← Category.assoc,
    simplicialJoinInr_naturality (idemToIdemPlus.{u}) (𝟙 (Δ[0] : SSet.{u})),
    Category.id_comp, terminalNerveCone_inr WalkingRetract.isTerminalY.{u}, nervePoint_eq_const]

/-- HTT Proposition 4.4.5.12 at `Y`. For every strong retraction diagram in a
quasicategory, the canonical cocone on its restriction to `Idem` is a colimit. -/
theorem isColimitDiagram_strongRetractionCone {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) : IsColimitDiagram (strongRetractionCone ≫ F) := by
  rw [strongRetractionCone, Category.assoc]
  exact (isColimitDiagram_restrict_iff isCofinal_idemToIdemPlus _).1
    (isColimitDiagram_terminalNerveCone WalkingRetract.isTerminalY F)

/-- The edge from the unique base vertex to the apex in the right cone on
the walking idempotent. -/
def strongRetractionConeLeg : (Δ[1] : SSet.{u}) ⟶ simplicialJoin Idem Δ[0] :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map
      (nervePoint (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) ×ₘ 𝟙 (Δ[0] : SSet.{u}))

/-- The base-to-apex leg of the canonical cone is the actual retraction
`r : X ⟶ Y`, in the ordinary nerve of the walking retract. -/
theorem strongRetractionConeLeg_comp :
    SSet.yonedaEquiv (strongRetractionConeLeg.{u} ≫ strongRetractionCone) =
      ComposableArrows.mk₁ WalkingRetract.r.{u} := by
  let t : (Δ[1] : SSet.{u}) ⟶ IdemPlus.{u} :=
    strongRetractionConeLeg ≫ strongRetractionCone
  have hinl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (1 : Fin 2) := by
    rw [simplicialJoinStdIso_inl]
    congr 1
    ext i
    fin_cases i
    rfl
  have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom = stdSimplex.δ (0 : Fin 2) := by
    rw [simplicialJoinStdIso_inr]
    congr 1
    ext i
    fin_cases i
    rfl
  have hfirst : stdSimplex.δ (1 : Fin 2) ≫ t = nervePoint WalkingRetract.X := by
    dsimp only [t, strongRetractionConeLeg]
    rw [← hinl]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (simplicialJoinInl _ _),
      simplicialJoinInl_naturality, Category.assoc, strongRetractionCone_inl]
    rw [nervePoint_eq_const, idemToIdemPlus, SSet.const_comp, nervePoint_eq_const]
    congr 1
  have hlast : stdSimplex.δ (0 : Fin 2) ≫ t = nervePoint WalkingRetract.Y := by
    dsimp only [t, strongRetractionConeLeg]
    rw [← hinr]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinInr_naturality, Category.id_comp, strongRetractionCone_inr, nervePoint_eq_const]
  obtain ⟨a, b, f, ht⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv t)
  have ha := congrArg SSet.yonedaEquiv hfirst
  have hb := congrArg SSet.yonedaEquiv hlast
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ht, δ_one_mk₁] at ha
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ht, δ_zero_mk₁] at hb
  have ha' : a = WalkingRetract.X := by
    change nerveEquiv.symm a = SSet.yonedaEquiv (nervePoint WalkingRetract.X) at ha
    exact nerveEquiv.symm.injective (ha.trans (Equiv.apply_symm_apply _ _))
  have hb' : b = WalkingRetract.Y := by
    change nerveEquiv.symm b = SSet.yonedaEquiv (nervePoint WalkingRetract.Y) at hb
    exact nerveEquiv.symm.injective (hb.trans (Equiv.apply_symm_apply _ _))
  subst a b
  exact ht.trans (congrArg ComposableArrows.mk₁ (WalkingRetract.hom_X_Y f))

/-- The relative overcategory `Idem / v` in the walking retract, formed over
the actual overcategory projection into `Idem⁺`. -/
abbrev strongRetractionSlice (v : WalkingRetract) : SSet.{u} :=
  pullback idemToIdemPlus.{u} (simplicialOvercategoryProjection
    (nervePoint v : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}))

/-- The evaluation cone on the actual relative overcategory at `v`. -/
def strongRetractionSliceCone (v : WalkingRetract) :
    simplicialJoin (strongRetractionSlice.{u} v) (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} :=
  (simplicialOvercategoryHomEquiv (nervePoint v) _ (pullback.snd _ _)).val

/-- The base of the evaluation cone projects to `Idem` and then includes into `Idem⁺`. -/
@[reassoc (attr := simp)]
theorem strongRetractionSliceCone_inl (v : WalkingRetract) :
    simplicialJoinInl (strongRetractionSlice.{u} v) Δ[0] ≫ strongRetractionSliceCone v =
      pullback.fst idemToIdemPlus.{u} (simplicialOvercategoryProjection (nervePoint v)) ≫
        idemToIdemPlus.{u} := by
  rw [strongRetractionSliceCone, ← simplicialOvercategoryProjection_homEquiv, pullback.condition]

/-- The apex of the evaluation cone is the specified vertex of the walking retract. -/
@[reassoc (attr := simp)]
theorem strongRetractionSliceCone_inr (v : WalkingRetract) :
    simplicialJoinInr (strongRetractionSlice.{u} v) Δ[0] ≫ strongRetractionSliceCone v =
      nervePoint v :=
  (simplicialOvercategoryHomEquiv _ _ _).property

/-- The overcategory `Idem / Y` in the strong retraction diagram. -/
abbrev strongRetractionSliceY : SSet.{u} := strongRetractionSlice WalkingRetract.Y

/-- The relative overcategory projects isomorphically to `Idem`. -/
def strongRetractionSliceYIso : (Idem : SSet.{u}) ≅ strongRetractionSliceY.{u} :=
  letI := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal WalkingRetract.isTerminalY.{u}
  (asIso (pullback.fst idemToIdemPlus.{u} _)).symm

/-- Under the relative slice isomorphism, projecting the source's upper
horizontal map back to `Idem⁺` recovers the original inclusion. -/
theorem strongRetractionSliceYIso_hom_snd_projection :
    strongRetractionSliceYIso.{u}.hom ≫ pullback.snd _ _ ≫
      simplicialOvercategoryProjection
        (nervePoint WalkingRetract.Y : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u}) =
        idemToIdemPlus.{u} := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal WalkingRetract.isTerminalY.{u}
  rw [← pullback.condition]
  change strongRetractionSliceYIso.{u}.hom ≫ strongRetractionSliceYIso.{u}.inv ≫
    idemToIdemPlus.{u} = idemToIdemPlus.{u}
  exact Iso.hom_inv_id_assoc strongRetractionSliceYIso _

/-- The actual evaluation cone on the relative overcategory of the walking
idempotent at the retract vertex. -/
def strongRetractionSliceYCone :
    simplicialJoin strongRetractionSliceY.{u} (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} :=
  strongRetractionSliceCone WalkingRetract.Y

/-- The relative overcategory evaluation cone gives the canonical colimit cone
on `Idem` under the two projection isomorphisms. -/
theorem strongRetractionSliceYCone_restrict :
    simplicialJoinBifunctor.map (strongRetractionSliceYIso.{u}.hom ×ₘ
      𝟙 (Δ[0] : SSet.{u})) ≫ strongRetractionSliceYCone = strongRetractionCone := by
  let := isIso_simplicialOvercategoryProjection_nerve_of_isTerminal WalkingRetract.isTerminalY.{u}
  let p : (Δ[0] : SSet.{u}) ⟶ IdemPlus.{u} := nervePoint WalkingRetract.Y
  let π := simplicialOvercategoryProjection p
  have h : strongRetractionSliceYIso.{u}.hom ≫ pullback.snd _ _ =
      idemToIdemPlus.{u} ≫ inv π := by
    apply (cancel_mono π).1
    rw [Category.assoc, strongRetractionSliceYIso_hom_snd_projection,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [strongRetractionSliceYCone, strongRetractionSliceCone, ← simplicialOvercategoryHomEquiv_naturality,
    h, simplicialOvercategoryHomEquiv_naturality]
  rfl

/-- HTT Proposition 4.4.5.12 at `Y`, expressed on the source's relative
overcategory and with its actual evaluation map. -/
theorem isColimitDiagram_strongRetractionSliceYCone {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) : IsColimitDiagram (strongRetractionSliceYCone ≫ F) := by
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso strongRetractionSliceYIso.{u}.hom) _).2
  rw [← Category.assoc, strongRetractionSliceYCone_restrict]
  exact isColimitDiagram_strongRetractionCone F

private abbrev idemObj : WalkingIdempotent.{u} := SingleObj.star _

private theorem idemPoint_comp :
    (nervePoint idemObj : (Δ[0] : SSet.{u}) ⟶ Idem) ≫ idemToIdemPlus =
      nervePoint WalkingRetract.X := by
  simpa only [nervePoint_eq_const, Category.id_comp] using const_idemVertex_comp.{u}

private def idemOvercategoryChange :
    simplicialOvercategory (nervePoint idemObj : (Δ[0] : SSet.{u}) ⟶ Idem) ⟶
      simplicialOvercategory (nervePoint WalkingRetract.X) :=
  simplicialOvercategoryChange (nervePoint idemObj) (𝟙 _) idemToIdemPlus
    (by rw [Category.id_comp, idemPoint_comp])

private theorem idemOvercategoryChange_projection :
    idemOvercategoryChange.{u} ≫ simplicialOvercategoryProjection (nervePoint WalkingRetract.X) =
      simplicialOvercategoryProjection (nervePoint idemObj) ≫ idemToIdemPlus :=
  simplicialOvercategoryChange_projection _ _ _ _

private theorem idemOvercategoryChange_evaluation {A : SSet.{u}}
    (f : A ⟶ simplicialOvercategory (nervePoint idemObj)) :
    (simplicialOvercategoryHomEquiv (nervePoint WalkingRetract.X) A (f ≫ idemOvercategoryChange)).val =
      (simplicialOvercategoryHomEquiv (nervePoint idemObj) A f).val ≫ idemToIdemPlus := by
  rw [idemOvercategoryChange, simplicialOvercategoryHomEquiv_change, ← prod_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The overcategory of `Idem` at its point maps to the relative overcategory of `Idem`
inside `Idem⁺` at `X`. -/
def strongRetractionSliceXComparison :
    simplicialOvercategory (nervePoint (SingleObj.star (ULift.{u} WalkingIdempotentEnd)) :
      (Δ[0] : SSet.{u}) ⟶ Idem) ⟶
      strongRetractionSlice WalkingRetract.X :=
  pullback.lift (simplicialOvercategoryProjection (nervePoint idemObj)) idemOvercategoryChange
    idemOvercategoryChange_projection.symm

private theorem strongRetractionSliceXComparison_snd :
    strongRetractionSliceXComparison.{u} ≫ pullback.snd _ _ = idemOvercategoryChange :=
  pullback.lift_snd _ _ _

private theorem strongRetractionSliceXComparison_fst :
    strongRetractionSliceXComparison.{u} ≫ pullback.fst _ _ =
      simplicialOvercategoryProjection (nervePoint idemObj) :=
  pullback.lift_fst _ _ _

/-- Since `Idem` is full on `X`, a relative cone at `X` already takes values in `Idem`. -/
instance isIso_strongRetractionSliceXComparison : IsIso strongRetractionSliceXComparison.{u} := by
  apply isIso_of_bijective_comp
  intro n
  let p : (Δ[0] : SSet.{u}) ⟶ Idem := nervePoint idemObj
  let q : (Δ[0] : SSet.{u}) ⟶ IdemPlus := nervePoint WalkingRetract.X
  let e := simplicialOvercategoryHomEquiv p (Δ[n] : SSet.{u})
  let e' := simplicialOvercategoryHomEquiv q (Δ[n] : SSet.{u})
  constructor
  · intro a b h
    apply e.injective
    apply Subtype.ext
    apply (cancel_mono idemToIdemPlus).1
    rw [← idemOvercategoryChange_evaluation, ← idemOvercategoryChange_evaluation]
    have hs := congrArg (· ≫ pullback.snd _ _) h
    simp only [Category.assoc, strongRetractionSliceXComparison_snd] at hs
    exact congrArg (fun z ↦ (e' z).val) hs
  · intro z
    let a := z ≫ pullback.fst idemToIdemPlus (simplicialOvercategoryProjection q)
    let b := z ≫ pullback.snd idemToIdemPlus (simplicialOvercategoryProjection q)
    let g := (e' b).val
    have hbase : simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ g = a ≫ idemToIdemPlus := by
      rw [← simplicialOvercategoryProjection_homEquiv]
      simp only [a, b, Category.assoc, pullback.condition]
    have hapex : simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ g = q := (e' b).property
    have hrange : SSet.Subcomplex.range g ≤ SSet.Subcomplex.range idemToIdemPlus.{u} := by
      rw [range_idemToIdemPlus_eq_fullSubcategory]
      apply simplicialJoin_range_le_fullSubcategory
      · rw [hbase, ← range_idemToIdemPlus_eq_fullSubcategory, SSet.Subcomplex.range_comp]
        exact SSet.Subcomplex.image_le_range _ _
      · rw [hapex, ← range_idemToIdemPlus_eq_fullSubcategory, show q = p ≫ idemToIdemPlus from
          idemPoint_comp.symm,
          SSet.Subcomplex.range_comp]
        exact SSet.Subcomplex.image_le_range _ _
    let g₀ := (SSet.Subcomplex.range idemToIdemPlus).lift g hrange ≫
      inv (SSet.Subcomplex.toRange idemToIdemPlus)
    have hg₀ : g₀ ≫ idemToIdemPlus = g := by
      change _ ≫ inv (SSet.Subcomplex.toRange idemToIdemPlus) ≫
        SSet.Subcomplex.toRange idemToIdemPlus ≫ (SSet.Subcomplex.range idemToIdemPlus).ι = _
      rw [IsIso.inv_hom_id_assoc, SSet.Subcomplex.lift_ι]
    have hg₀_apex : simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ g₀ = p := by
      apply (cancel_mono idemToIdemPlus).1
      rw [Category.assoc, hg₀, hapex, idemPoint_comp]
    let w := e.symm ⟨g₀, hg₀_apex⟩
    refine ⟨w, pullback.hom_ext ?_ ?_⟩
    · simp only [Category.assoc, strongRetractionSliceXComparison_fst]
      apply (cancel_mono idemToIdemPlus).1
      rw [simplicialOvercategoryProjection_homEquiv]
      change (_ ≫ (e (e.symm ⟨g₀, hg₀_apex⟩)).val) ≫ idemToIdemPlus = _
      rw [Equiv.apply_symm_apply, Category.assoc, hg₀, hbase]
    · simp only [Category.assoc, strongRetractionSliceXComparison_snd]
      apply e'.injective
      apply Subtype.ext
      rw [idemOvercategoryChange_evaluation]
      change (e (e.symm ⟨g₀, hg₀_apex⟩)).val ≫ idemToIdemPlus = g
      rw [Equiv.apply_symm_apply, hg₀]

private def overIdentityPoint {D : Type u} [Category.{v} D] (x : D) :
    (Δ[0] : SSet.{max u v}) ⟶ simplicialOvercategory (nervePoint x) :=
  (simplicialOvercategoryHomEquiv (nervePoint x) _).symm
    ⟨SSet.const (nerveVertex x), (SSet.comp_const _ _).trans (nervePoint_eq_const x).symm⟩

private theorem overIdentityPoint_nerveOvercategoryIso {D : Type u} [Category.{v} D] (x : D) :
    overIdentityPoint x ≫ (nerveOvercategoryIso D x).hom = nervePoint (Over.mk (𝟙 x)) := by
  let g : {f : simplicialJoin (Δ[0] : SSet.{max u v}) Δ[0] ⟶ nerve D //
      simplicialJoinInr Δ[0] Δ[0] ≫ f = nervePoint x} :=
    ⟨SSet.const (nerveVertex x), (SSet.comp_const _ _).trans (nervePoint_eq_const x).symm⟩
  have hg : simplicialOvercategorySimplexEquiv (nervePoint x) ⦋0⦌
      (SSet.yonedaEquiv (overIdentityPoint x)) = g := by
    change simplicialOvercategoryStdHomEquiv (nervePoint x) ⦋0⦌ (overIdentityPoint x) = g
    rw [← simplicialOvercategoryHomEquiv_stdSimplex, overIdentityPoint, Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (nervePoint (Over.mk (𝟙 x))) =
    nerveEquiv.symm (Over.mk (𝟙 x)) from SSet.yonedaEquiv.apply_symm_apply _]
  apply nerveEquiv.injective
  change (nerveSliceSimplexEquiv x 0 (SSet.yonedaEquiv (overIdentityPoint x))).obj 0 = _
  simp only [nerveSliceSimplexEquiv, Equiv.trans_apply]
  rw [hg]
  have hchain : joinedArrowsEquiv D 0 g.val = (Functor.const (Fin 2)).obj x := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ SSet.const (nerveVertex x)) = _
    rw [SSet.comp_const]
    refine ComposableArrows.ext₁ rfl rfl ?_
    change 𝟙 x = 𝟙 x ≫ 𝟙 x ≫ 𝟙 x
    simp
  have hsub : ((joinedArrowsEquiv D 0).subtypeEquiv (joinedArrowsEquiv_restriction x 0)) g =
      (⟨(Functor.const (Fin 2)).obj x, rfl⟩ : { F : ComposableArrows D 1 // F.right = x }) :=
    Subtype.ext hchain
  rw [hsub]
  change Over.mk ((𝟙 x) ≫ 𝟙 x) = _
  simp

private theorem isCofinal_overIdentityPoint {D : Type u} [Category.{v} D] (x : D) :
    IsCofinal (overIdentityPoint x) := by
  have hterminal : IsTerminal (Over.mk (𝟙 x)) := Over.mkIdTerminal
  have h : IsCofinal (nervePoint (Over.mk (𝟙 x))) := by
    rw [nervePoint_eq_const]
    exact isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      ((isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨hterminal⟩).rightAnodyneExtensions_point)
  have e : overIdentityPoint x = nervePoint (Over.mk (𝟙 x)) ≫ (nerveOvercategoryIso D x).inv := by
    rw [← overIdentityPoint_nerveOvercategoryIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact h.comp (isCofinal_of_isIso _)

/-- The vertex of the relative slice at `X` represented by the actual identity of `X`. -/
def strongRetractionSliceXIdentity : (Δ[0] : SSet.{u}) ⟶ strongRetractionSlice WalkingRetract.X :=
  overIdentityPoint idemObj ≫ strongRetractionSliceXComparison

/-- Restriction of the actual evaluation cone at `X` to the identity vertex is the
constant cone, whose leg is the identity. -/
theorem strongRetractionSliceCone_restrict_identity :
    simplicialJoinBifunctor.map (strongRetractionSliceXIdentity.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      strongRetractionSliceCone WalkingRetract.X = SSet.const (nerveVertex WalkingRetract.X) := by
  rw [strongRetractionSliceCone, ← simplicialOvercategoryHomEquiv_naturality,
    strongRetractionSliceXIdentity, Category.assoc, strongRetractionSliceXComparison_snd,
    idemOvercategoryChange_evaluation, overIdentityPoint, Equiv.apply_symm_apply, SSet.const_comp]
  rfl

/-- The relative evaluation cone of a strong retraction diagram at `X` is a colimit. -/
theorem isColimitDiagram_strongRetractionSliceXCone {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) : IsColimitDiagram (strongRetractionSliceCone WalkingRetract.X ≫ F) := by
  have h : IsCofinal strongRetractionSliceXIdentity.{u} :=
    (isCofinal_overIdentityPoint idemObj).comp (isCofinal_of_isIso strongRetractionSliceXComparison)
  apply (isColimitDiagram_restrict_iff h _).2
  rw [← Category.assoc, strongRetractionSliceCone_restrict_identity, SSet.const_comp]
  exact isColimitDiagram_constPoint _

/-- HTT Proposition 4.4.5.12. Every strong retraction diagram is a left Kan
extension of its restriction to the walking idempotent: the actual relative
overcategory evaluation cone is colimiting at every vertex of `Idem⁺`. -/
theorem strongRetraction_isLeftKanExtension {C : SSet.{u}} [C.Quasicategory]
    (F : IdemPlus.{u} ⟶ C) (v : WalkingRetract) :
    IsColimitDiagram (strongRetractionSliceCone v ≫ F) := by
  cases v
  · exact isColimitDiagram_strongRetractionSliceXCone F
  · exact isColimitDiagram_strongRetractionSliceYCone F

end

end HigherToposTheory
