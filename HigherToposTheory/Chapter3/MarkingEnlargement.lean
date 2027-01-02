module

public import HigherToposTheory.Chapter3.CartesianTrivialFibrations
public import HigherToposTheory.Chapter1.FullSubcategory

import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Enlargement of a marking

[HTT Lemma 3.2.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=191)
(April 2017, printed p. 173) characterizes when the identity map that
enlarges a marking is a trivial cofibration over the point.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

public section

namespace HigherToposTheory.MarkedSSet

/-- A marked simplicial set over the terminal standard simplex. -/
abbrev overPoint (X : MarkedSSet.{u}) : MarkedSSetOver (Δ[0] : SSet.{u}) :=
  MarkedSSetOver.mk X (stdSimplex.isTerminalObj₀.from X.obj)

/-- The identity underlying map from one marking on `X` to a larger marking. -/
@[expose]
def markingInclusionOverPoint (X : SSet.{u}) {E E' : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hE : ∀ x : X _⦋0⦌, SSet.const x ∈ E)
    (hEE' : E ⊆ E') :
    overPoint ⟨X, E, hE⟩ ⟶ overPoint ⟨X, E', fun x ↦ hEE' (hE x)⟩ :=
  Over.homMk ⟨𝟙 X, fun h ↦ by simpa using hEE' h⟩ (hom_ext (Category.id_comp _))

@[simp]
theorem markingInclusionOverPoint_left_hom (X : SSet.{u})
    {E E' : Set ((Δ[1] : SSet.{u}) ⟶ X)} (hE : ∀ x : X _⦋0⦌, SSet.const x ∈ E)
    (hEE' : E ⊆ E') : (markingInclusionOverPoint X hE hEE').left.hom = 𝟙 X := rfl

/-- Forget the marking and the terminal-base condition in the flat mapping space. -/
abbrev flatMapOverPointInclusion (U V : MarkedSSetOver (Δ[0] : SSet.{u})) :
    (flatMapOver U V : SSet.{u}) ⟶ (ihom U.left.obj).obj V.left.obj :=
  (flatMapOver U V).ι ≫ (ihomSubcomplex U.left V.left).ι

private theorem slice_uncurry {A B K : SSet.{u}} (g : K ⟶ (ihom A).obj B) (v : K _⦋0⦌) :
    lift (𝟙 A) (SSet.const v) ≫ uncurry g =
      (functionSpaceVertexEquiv A B).symm (g.app (op ⦋0⦌) v) := by
  let w : (Δ[0] : SSet.{u}) ⟶ K := SSet.yonedaEquiv.symm v
  let s := lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)
  have hs : s ≫ A ◁ w = lift (𝟙 A) (SSet.const v) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [s]
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      simp [w, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rw [← hs, Category.assoc, ← uncurry_natural_left,
    show w ≫ g = SSet.yonedaEquiv.symm (g.app (op ⦋0⦌) v) by
      rw [SSet.yonedaEquiv_symm_comp]]
  let f := (functionSpaceVertexEquiv A B).symm (g.app (op ⦋0⦌) v)
  have hf := Equiv.apply_symm_apply (functionSpaceVertexEquiv A B) (g.app (op ⦋0⦌) v)
  have hid : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{u})
  dsimp only [functionSpaceDiagramPoint] at h
  rw [hid, Category.id_comp, hf] at h
  rw [h, lift_fst_assoc, Category.id_comp]

private theorem markedTensor_flat_iff_slices {U V : MarkedSSet.{u}} {K : SSet.{u}}
    (f : U.obj ⊗ K ⟶ V.obj) :
    IsMarkedTensorHom U (flat.obj K) V f ↔
      ∀ v : K _⦋0⦌, ∀ e ∈ U.marked, e ≫ (lift (𝟙 U.obj) (SSet.const v) ≫ f) ∈ V.marked := by
  constructor
  · intro h v e he
    rw [← Category.assoc]
    apply h
    · simpa using he
    · exact ⟨v, by rw [Category.assoc, lift_snd, SSet.comp_const]⟩
  · intro h c hU hK
    obtain ⟨v, hv⟩ := (mem_flat_marked_iff K _).1 hK
    have hc : c = (c ≫ fst _ _) ≫ lift (𝟙 U.obj) (SSet.const v) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa only [Category.assoc, lift_snd, SSet.comp_const] using hv.symm
    exact hc.symm ▸ (by simpa only [Category.assoc] using h v (c ≫ fst _ _) hU)

/-- The flat mapping space over the point is the actual full subcomplex of the
ordinary exponential on the marking-preserving maps. -/
theorem range_flatMapOverPointInclusion (U V : MarkedSSetOver (Δ[0] : SSet.{u})) :
    Subcomplex.range (flatMapOverPointInclusion U V) =
      fullSubcategory ((ihom U.left.obj).obj V.left.obj)
        (fun v ↦ ∀ e ∈ U.left.marked,
          e ≫ (functionSpaceVertexEquiv U.left.obj V.left.obj).symm (HomotopyCategory.objEquiv v)
            ∈ V.left.marked) := by
  have hr : Subcomplex.range (flatMapOverPointInclusion U V) = ihomSubcomplex U.left V.left := by
    ext d z
    constructor
    · rintro ⟨⟨x, _⟩, rfl⟩
      exact x.property
    · intro hz
      let x : (MarkedSSet.flatMap U.left V.left).obj d := ⟨z, hz⟩
      exact ⟨⟨x, (mem_flatMapOver_iff U V x).2 (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩, rfl⟩
  rw [hr]
  ext d z
  rw [mem_ihomSubcomplex_iff, markedTensor_flat_iff_slices, mem_fullSubcategory_obj]
  simp only [slice_uncurry]
  have hApp (v : (stdSimplex.obj d.unop) _⦋0⦌) :
      (SSet.yonedaEquiv.symm z).app (op ⦋0⦌) v =
        ((ihom U.left.obj).obj V.left.obj).map (stdSimplex.objEquiv v).op z :=
    @SSet.yonedaEquiv_symm_app ((ihom U.left.obj).obj V.left.obj) d.unop ⦋0⦌ z v
  constructor
  · intro h v
    change ∀ e ∈ U.left.marked, e ≫ (functionSpaceVertexEquiv _ _).symm
      (((ihom U.left.obj).obj V.left.obj).map v.op z) ∈ V.left.marked
    simpa only [hApp, Equiv.apply_symm_apply] using h (stdSimplex.objEquiv.symm v)
  · intro h v
    rw [hApp]
    exact h (stdSimplex.objEquiv v)

/-- Precomposition agrees with ordinary precomposition in the exponential. -/
theorem flatMapOverPointInclusion_precomp {U U' : MarkedSSetOver (Δ[0] : SSet.{u})}
    (i : U ⟶ U') (V : MarkedSSetOver (Δ[0] : SSet.{u})) :
    flatMapOverPrecomp i V ≫ flatMapOverPointInclusion U V =
      flatMapOverPointInclusion U' V ≫ (pre i.left.hom).app V.left.obj := by
  have h := congrArg MarkedSSet.Hom.hom
    (markedMapOverEquiv_comp_precomp i V (𝟙 (markedMapOver U' V)))
  simp only [Category.id_comp, markedMapOverEquiv_apply_coe, comp_hom, whiskerRight_hom] at h
  change tensorHomUnderlying (uncurryHom (markedMapOverPrecomp i V ≫ comapHom _ _)) =
    i.left.hom ▷ _ ≫ tensorHomUnderlying (uncurryHom ((𝟙 _) ≫ comapHom _ _)) at h
  simp only [Category.id_comp, tensorHomUnderlying_uncurryHom, comp_hom] at h
  apply uncurry_injective
  rw [uncurry_pre_app]
  exact h

private theorem markedOverPoint_iff_isIso {Q : SSet.{u}} [Q.Quasicategory]
    {p : Q ⟶ Δ[0]} (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{u}) ⟶ Q) :
    e ∈ (natural p hp).marked ↔ IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv e))) := by
  rw [mem_natural_marked_iff]
  simpa only [Edge.mk'_edge, Equiv.symm_apply_apply] using
    isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀
      (Edge.mk' (yonedaEquiv e))

private theorem comparison_arrow_isIso_iff {Q : SSet.{u}} [Q.Quasicategory]
    (g : (Δ[1] : SSet.{u}) ⟶ Q) :
    IsIso ((ArrowHomotopyComparison.comparison Q).obj
      (HomotopyCategory.mk (functionSpaceVertexEquiv Δ[1] Q g))).hom ↔
    IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv g))) := by
  rw [ArrowHomotopyComparison.comparison_obj_mk]
  change IsIso (HomotopyCategory.homMk (ArrowHomotopyComparison.evaluatedEdge _)) ↔ _
  rw [← isCartesianEdge_iff_isIso_homMk_of_isTerminal
      (stdSimplex.isTerminalObj₀.from Q) stdSimplex.isTerminalObj₀,
    ← isCartesianEdge_iff_isIso_homMk_of_isTerminal
      (stdSimplex.isTerminalObj₀.from Q) stdSimplex.isTerminalObj₀,
    ArrowHomotopyComparison.evaluatedEdge_edge_uncurry, Edge.mk'_edge]
  have hv : functionSpaceVertexEquiv Δ[1] Q g = SSet.unitHomEquiv _ (curry' g) := by
    rfl
  simp only [hv, Equiv.symm_apply_apply, uncurry'_curry']

/-- The property of taking a specified edge to an equivalence is invariant
under isomorphism in the homotopy category of the actual exponential. -/
private theorem isIso_edgeImage_of_isomorphic {X Q : SSet.{u}} [Q.Quasicategory]
    {f g : X ⟶ Q}
    (i : HomotopyCategory.mk (functionSpaceVertexEquiv X Q f) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv X Q g))
    (e : (Δ[1] : SSet.{u}) ⟶ X)
    (hg : IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ g))))) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ f)))) := by
  let F := mapHomotopyCategory ((pre e).app Q)
  have eqObj (k : X ⟶ Q) :
      F.obj (HomotopyCategory.mk (functionSpaceVertexEquiv X Q k)) =
        HomotopyCategory.mk (functionSpaceVertexEquiv Δ[1] Q (e ≫ k)) :=
    congrArg HomotopyCategory.mk (functionSpaceVertexEquiv_pre e k)
  let j := (ArrowHomotopyComparison.comparison Q).mapIso
    (eqToIso (eqObj f).symm ≪≫ F.mapIso i ≪≫ eqToIso (eqObj g))
  have hj := (MorphismProperty.isomorphisms Q.HomotopyCategory).arrow_iso_iff j
  exact (comparison_arrow_isIso_iff (e ≫ f)).1
    (hj.2 ((comparison_arrow_isIso_iff (e ≫ g)).2 hg))

private theorem preservesMarking_iff_mem_range
    (U V : MarkedSSetOver (Δ[0] : SSet.{u})) (f : U.left.obj ⟶ V.left.obj) :
    functionSpaceVertexEquiv U.left.obj V.left.obj f ∈
      (Subcomplex.range (flatMapOverPointInclusion U V)).obj (op ⦋0⦌) ↔
        ∀ e ∈ U.left.marked, e ≫ f ∈ V.left.marked := by
  rw [range_flatMapOverPointInclusion, mem_fullSubcategory_obj_zero]
  change (∀ e ∈ U.left.marked, e ≫ (functionSpaceVertexEquiv U.left.obj V.left.obj).symm
    (functionSpaceVertexEquiv U.left.obj V.left.obj f) ∈ V.left.marked) ↔ _
  rw [Equiv.symm_apply_apply]

private theorem isIso_of_equalRange_of_comp
    {A B C : SSet.{u}} {r : A ⟶ B} {i : A ⟶ C} {j : B ⟶ C}
    [Mono i] [Mono j] (w : r ≫ j = i)
    (h : Subcomplex.range i = Subcomplex.range j) : IsIso r := by
  have hr : r ≫ Subcomplex.toRange j =
      Subcomplex.toRange i ≫ (Subcomplex.eqToIso h).hom := by
    apply (cancel_mono (Subcomplex.range j).ι).1
    rw [Category.assoc, Subcomplex.toRange_ι, w, Category.assoc]
    change i = Subcomplex.toRange i ≫ (Subcomplex.homOfLE h.le ≫ (Subcomplex.range j).ι)
    rw [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  have : IsIso (r ≫ Subcomplex.toRange j) := by
    rw [hr]
    infer_instance
  exact IsIso.of_isIso_comp_right r (Subcomplex.toRange j)

/-- HTT Lemma 3.2.1.10. An enlargement of the marking is a trivial
cofibration over the point if and only if all maps to quasicategories that
take the original marked edges to equivalences also take the added ones
to equivalences. -/
theorem markingInclusionOverPoint_trivialCofibration_iff
    (X : SSet.{u}) {E E' : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hE : ∀ x : X _⦋0⦌, SSet.const x ∈ E) (hEE' : E ⊆ E') :
    (cofibrationsOver (Δ[0] : SSet.{u}) (markingInclusionOverPoint X hE hEE') ∧
      IsCartesianEquivalence (markingInclusionOverPoint X hE hEE')) ↔
      ∀ (Q : SSet.{u}) [Q.Quasicategory] (f : X ⟶ Q),
        (∀ e ∈ E, IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ f))))) →
          ∀ e ∈ E', IsIso (HomotopyCategory.homMk (Edge.mk' (yonedaEquiv (e ≫ f)))) := by
  let U := overPoint ⟨X, E, hE⟩
  let U' := overPoint ⟨X, E', fun x ↦ hEE' (hE x)⟩
  let i : U ⟶ U' := markingInclusionOverPoint X hE hEE'
  have comm (V : MarkedSSetOver (Δ[0] : SSet.{u})) :
      flatMapOverPrecomp i V ≫ flatMapOverPointInclusion U V =
        flatMapOverPointInclusion U' V := by
    rw [flatMapOverPointInclusion_precomp]
    change flatMapOverPointInclusion U' V ≫ (pre (𝟙 X)).app V.left.obj = _
    rw [MonoidalClosed.pre_id X, NatTrans.id_app]
    exact Category.comp_id _
  constructor
  · rintro ⟨_, hi⟩ Q _ f hf e he
    let p : Q ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from Q
    let hp := isCartesianFibration_toPoint Q
    let V := MarkedSSetOver.mk (natural p hp) p
    let r := flatMapOverPrecomp i V
    let j := flatMapOverPointInclusion U V
    let j' := flatMapOverPointInclusion U' V
    let v := functionSpaceVertexEquiv X Q f
    have hv : v ∈ (Subcomplex.range j).obj (op ⦋0⦌) :=
      (preservesMarking_iff_mem_range U V f).2
        (fun d hd ↦ (markedOverPoint_iff_isIso hp _).2 (hf d hd))
    obtain ⟨a, ha⟩ := hv
    let : (mapHomotopyCategory r).IsEquivalence := (hi p hp).isEquivalence_mapHomotopyCategory
    obtain ⟨b, ⟨k⟩⟩ := Functor.EssSurj.mem_essImage (mapHomotopyCategory r)
      (HomotopyCategory.mk a)
    let b₀ := HomotopyCategory.objEquiv b
    let g := (functionSpaceVertexEquiv X Q).symm (j'.app (op ⦋0⦌) b₀)
    have hb : functionSpaceVertexEquiv X Q g = j'.app (op ⦋0⦌) b₀ :=
      Equiv.apply_symm_apply _ _
    have hg := (preservesMarking_iff_mem_range U' V g).1
      (hb.symm ▸ ⟨b₀, rfl⟩)
    have hk : j.app (op ⦋0⦌) (r.app (op ⦋0⦌) b₀) = j'.app (op ⦋0⦌) b₀ := by
      change (r ≫ j).app (op ⦋0⦌) b₀ = j'.app (op ⦋0⦌) b₀
      rw [show r ≫ j = j' from comm V]
    have k' := (mapHomotopyCategory j).mapIso k
    change HomotopyCategory.mk (j.app (op ⦋0⦌) (r.app (op ⦋0⦌) b₀)) ≅
      HomotopyCategory.mk (j.app (op ⦋0⦌) a) at k'
    have k'' : HomotopyCategory.mk (functionSpaceVertexEquiv X Q f) ≅
        HomotopyCategory.mk (functionSpaceVertexEquiv X Q g) :=
      eqToIso (congrArg HomotopyCategory.mk ha.symm) ≪≫ k'.symm ≪≫
        eqToIso (congrArg HomotopyCategory.mk (hk.trans hb.symm))
    exact isIso_edgeImage_of_isomorphic k'' e ((markedOverPoint_iff_isIso hp _).1 (hg e he))
  · intro h
    refine ⟨(cofibrations_iff i.left).2 (show Mono (𝟙 X) from inferInstance), ?_⟩
    intro Q p hp
    let : InnerFibration p := hp.innerFibration
    let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
    let : Q.Quasicategory := quasicategory_of_innerFibration p
    let V := MarkedSSetOver.mk (natural p hp) p
    have hrange : Subcomplex.range (flatMapOverPointInclusion U' V) =
        Subcomplex.range (flatMapOverPointInclusion U V) := by
      rw [range_flatMapOverPointInclusion, range_flatMapOverPointInclusion]
      congr 1
      funext v
      apply propext
      let f := (functionSpaceVertexEquiv X Q).symm (HomotopyCategory.objEquiv v)
      change (∀ e ∈ E', e ≫ f ∈ (natural p hp).marked) ↔
        (∀ e ∈ E, e ≫ f ∈ (natural p hp).marked)
      simp only [markedOverPoint_iff_isIso]
      exact ⟨fun hf e he ↦ hf e (hEE' he), h Q f⟩
    let := isIso_of_equalRange_of_comp (comm V) hrange
    exact SimplicialMap.IsCategoricalEquivalence.of_isIso (flatMapOverPrecomp i V)

end HigherToposTheory.MarkedSSet
