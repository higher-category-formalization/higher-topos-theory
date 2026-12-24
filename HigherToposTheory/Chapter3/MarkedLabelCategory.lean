module

public import HigherToposTheory.Chapter3.AmbientMarkedEvaluation
public import HigherToposTheory.Chapter3.EnrichedTransformationHomotopy
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter3.TerminalCartesianHomotopyInverse
import HigherToposTheory.Chapter3.CartesianIntervalMarkedEdge

/-!
# Simplicial categories of marked simplicial sets

For a family `val` of marked simplicial sets, `labelCategory val` is the opposite of the simplicial
category whose objects are the members of the family and whose simplicial Homs are the sharp mapping
spaces. For the family of all small quasicategories this is the category whose coherent nerve is
`Cat_∞ᵒᵖ`. The general family is needed because the values of a straightened diagram are
quasicategories of the larger universe.

* `labelEval` is the evaluation action, and `labelHom` is the map to a simplicial Hom that a marked
  action gives.
* `areHomotopic_nerve_of_labelMaps`: two simplicial functors `F` and `G` to `labelCategory val`
  induce homotopic maps on coherent nerves if there are categorical equivalences between the values
  of `G` and `F` that commute strictly with the actions. All members of the family are assumed to
  be quasicategories with the equivalences marked.
* `nonempty_iso_of_labelMap`: members of the family with categorically equivalent underlying
  simplicial sets are equivalent vertices of the coherent nerve.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A marked simplicial set is naturally marked if it is a quasicategory whose marked edges are
its equivalences. -/
@[expose] def MarkedSSet.IsNaturallyMarked (X : MarkedSSet.{u}) : Prop :=
  ∃ (C : SSet.{u}) (_ : C.Quasicategory), X = (MarkedSSet.naturalOverPoint C).left

section LabelCategory

variable {T : Type u}

/-- The indexing type of a family of marked simplicial sets, as the type of objects of the
simplicial category whose Homs are the sharp mapping spaces between the members. -/
@[expose, nolint unusedArguments] def LabelObj (_ : T → MarkedSSet.{u}) : Type u := T

variable (val : T → MarkedSSet.{u})

instance : EnrichedCategory SSet.{u} (LabelObj val) where
  Hom x y := MarkedSSet.sharpMap (val x) (val y)
  id x := eId SSet.{u} (show MarkedSSet.SharpEnrichment from val x)
  comp x y z := eComp SSet.{u} (show MarkedSSet.SharpEnrichment from val x)
    (show MarkedSSet.SharpEnrichment from val y) (show MarkedSSet.SharpEnrichment from val z)
  id_comp x y := e_id_comp SSet.{u} (show MarkedSSet.SharpEnrichment from val x)
    (show MarkedSSet.SharpEnrichment from val y)
  comp_id x y := e_comp_id SSet.{u} (show MarkedSSet.SharpEnrichment from val x)
    (show MarkedSSet.SharpEnrichment from val y)
  assoc w x y z := e_assoc SSet.{u} (show MarkedSSet.SharpEnrichment from val w)
    (show MarkedSSet.SharpEnrichment from val x) (show MarkedSSet.SharpEnrichment from val y)
    (show MarkedSSet.SharpEnrichment from val z)

/-- The opposite of the simplicial category of the members of a family of marked simplicial
sets. -/
abbrev labelCategory : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} (LabelObj val)ᵒᵖ

variable {val}

/-- The object of `labelCategory val` given by an index. -/
abbrev memberLabel (t : T) : labelCategory val := op (show LabelObj val from t)

/-- The marked simplicial set at an object of `labelCategory val`. -/
abbrev labelValue (x : labelCategory val) : MarkedSSet.{u} :=
  val (show (LabelObj val)ᵒᵖ from x).unop

/-- The simplicial Homs between quasicategories with the equivalences marked are Kan complexes. -/
theorem labelCategory_kanComplex (h : ∀ t, (val t).IsNaturallyMarked) (x y : labelCategory val) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  change (MarkedSSet.sharpMap (labelValue y) (labelValue x) : SSet.{u}).KanComplex
  obtain ⟨C, hC, e⟩ := h (show (LabelObj val)ᵒᵖ from x).unop
  rw [show labelValue x = _ from e]
  exact MarkedSSet.sharpMap_kanComplex _ C

/-- The inclusion of a Hom into the internal Hom of the underlying simplicial sets. -/
private abbrev labelInc (x y : labelCategory val) :
    (x ⟶[SSet.{u}] y) ⟶ (ihom (labelValue y).obj).obj (labelValue x).obj :=
  MarkedSSet.sharpHomInclusion (labelValue y) (labelValue x)

/-- The action of a Hom of `labelCategory val` on the underlying simplicial sets. -/
def labelEval (x y : labelCategory val) :
    (x ⟶[SSet.{u}] y) ⊗ (labelValue y).obj ⟶ (labelValue x).obj :=
  (MarkedSSet.sharpEvaluation (labelValue y) (labelValue x)).hom

private theorem labelEval_eq (x y : labelCategory val) :
    labelEval x y = (β_ _ _).hom ≫ uncurry (labelInc x y) :=
  MarkedSSet.sharpEvaluation_hom _ _

/-- The identity acts as the identity. -/
theorem labelEval_id (x : labelCategory val) :
    (λ_ (labelValue x).obj).inv ≫ eId SSet.{u} x ▷ (labelValue x).obj ≫ labelEval x x = 𝟙 _ := by
  have h : eId SSet.{u} x ≫ labelInc x x = MonoidalClosed.id (labelValue x).obj :=
    MarkedSSet.sharpEnrichment_id _
  rw [labelEval_eq, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, h]
  rw [MonoidalClosed.id_eq, uncurry_curry]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem labelEval_comp (x y z : labelCategory val) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (labelValue z).obj).inv ≫
      eComp SSet.{u} x y z ▷ (labelValue z).obj ≫ labelEval x z =
    (x ⟶[SSet.{u}] y) ◁ labelEval y z ≫ labelEval x y := by
  simp only [labelEval_eq]
  apply evaluation_comp_of_comp
  exact (Category.assoc _ _ _).trans
    (congrArg ((β_ _ _).hom ≫ ·) (MarkedSSet.sharpEnrichment_comp _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- A map to a Hom of `labelCategory val` is determined by the action it induces. -/
theorem labelEval_faithful {x y : labelCategory val} {K : SSet.{u}}
    {f g : K ⟶ (x ⟶[SSet.{u}] y)}
    (h : f ▷ (labelValue y).obj ≫ labelEval x y = g ▷ (labelValue y).obj ≫ labelEval x y) :
    f = g := by
  simp only [labelEval_eq, BraidedCategory.braiding_naturality_left_assoc,
    ← uncurry_natural_left] at h
  exact (cancel_mono (labelInc x y)).1
    (uncurry_injective ((cancel_epi (β_ K (labelValue y).obj).hom).1 h))

/-- The map to a Hom of `labelCategory val` given by a marked action. -/
def labelHom {x y : labelCategory val} {K : SSet.{u}}
    (m : MarkedSSet.sharp.obj K ⊗ labelValue y ⟶ labelValue x) : K ⟶ (x ⟶[SSet.{u}] y) :=
  (MarkedSSet.sharpMapEquiv K (labelValue y) (labelValue x)).symm m

set_option backward.isDefEq.respectTransparency false in
theorem labelHom_eval {x y : labelCategory val} {K : SSet.{u}}
    (m : MarkedSSet.sharp.obj K ⊗ labelValue y ⟶ labelValue x) :
    labelHom m ▷ (labelValue y).obj ≫ labelEval x y = m.hom := by
  rw [labelEval_eq, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]
  have hι : labelHom m ≫ labelInc x y = curry ((β_ (labelValue y).obj K).hom ≫ m.hom) := by
    change ((MarkedSSet.sharpMapEquiv K (labelValue y) (labelValue x)).symm m ≫
      (MarkedSSet.sharpMap _ _).ι) ≫ (MarkedSSet.ihomSubcomplex _ _).ι = _
    rfl
  rw [hι, uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

attribute [local irreducible] labelEval labelHom

/-- The action of a simplex of a Hom on a simplex of the value. -/
private abbrev lact {x y : labelCategory val} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (v : (labelValue y).obj.obj d) : (labelValue x).obj.obj d :=
  (labelEval x y).app d ⟨f, v⟩

private theorem lact_id (x : labelCategory val) {d : SimplexCategoryᵒᵖ}
    (v : (labelValue x).obj.obj d) : lact ((eId SSet.{u} x).app d PUnit.unit) v = v :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (labelEval_id x) d) v

private theorem lact_comp {x y z : labelCategory val} {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (g : (y ⟶[SSet.{u}] z).obj d)
    (v : (labelValue z).obj.obj d) :
    lact ((eComp SSet.{u} x y z).app d ⟨f, g⟩) v = lact f (lact g v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (labelEval_comp x y z) d) ⟨f, g, v⟩

private theorem lact_labelHom {x y : labelCategory val} {K : SSet.{u}}
    (m : MarkedSSet.sharp.obj K ⊗ labelValue y ⟶ labelValue x) {d : SimplexCategoryᵒᵖ}
    (k : K.obj d) (v : (labelValue y).obj.obj d) :
    lact ((labelHom m).app d k) v = m.hom.app d ⟨k, v⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (labelHom_eval m) d) ⟨k, v⟩

private theorem hom_ext_lact {x y : labelCategory val} {K : SSet.{u}}
    {f g : K ⟶ (x ⟶[SSet.{u}] y)}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d) (v : (labelValue y).obj.obj d),
      lact (f.app d k) v = lact (g.app d k) v) : f = g := by
  apply labelEval_faithful
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, v⟩
  exact h d k v

end LabelCategory

section Transformations

variable {T : Type u} {val : T → MarkedSSet.{u}} {B : SmallSimplicialCategory.{u}}

attribute [local irreducible] labelEval labelHom

/-- The vertex of a Hom of `labelCategory val` given by a marked map. -/
def labelPoint {x y : labelCategory val} (m : labelValue y ⟶ labelValue x) :
    𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] y) :=
  labelHom (snd (MarkedSSet.sharp.obj (𝟙_ SSet.{u})) (labelValue y) ≫ m)

private theorem lact_labelPoint {x y : labelCategory val} (m : labelValue y ⟶ labelValue x)
    {d : SimplexCategoryᵒᵖ} (k : (𝟙_ SSet.{u}).obj d) (v : (labelValue y).obj.obj d) :
    lact ((labelPoint m).app d k) v = m.hom.app d v :=
  lact_labelHom _ k v

set_option backward.isDefEq.respectTransparency false in
/-- A family of marked maps between the values of two functors to `labelCategory val` that is
compatible with the actions is an enriched transformation in the opposite direction. -/
def labelTransformation (F G : B ⟶ labelCategory val)
    (m : ∀ b : B, labelValue (G.obj b) ⟶ labelValue (F.obj b))
    (hm : ∀ x y : B, G.map x y ▷ (labelValue (G.obj y)).obj ≫
        labelEval (G.obj x) (G.obj y) ≫ (m x).hom =
      (F.map x y ⊗ₘ (m y).hom) ≫ labelEval (F.obj x) (F.obj y)) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) F ((show B ⟶ B from 𝟙 B).comp SSet.{u} G) where
  app b := labelPoint (x := F.obj b) (y := G.obj b) (m b)
  naturality x y := by
    rw [Center.tensorUnit_β]
    change (β_ (𝟙_ SSet.{u}) (x ⟶[SSet.{u}] y)).hom ≫
      (F.map x y ⊗ₘ labelPoint (m y)) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (G.obj y) =
      (labelPoint (m x) ⊗ₘ (𝟙 _ ≫ G.map x y)) ≫ eComp SSet.{u} (F.obj x) (G.obj x) (G.obj y)
    rw [Category.id_comp]
    apply hom_ext_lact
    rintro d ⟨k, f⟩ v
    change lact ((eComp SSet.{u} (F.obj x) (F.obj y) (G.obj y)).app d
      ⟨(F.map x y).app d f, (labelPoint (m y)).app d k⟩) v =
      lact ((eComp SSet.{u} (F.obj x) (G.obj x) (G.obj y)).app d
      ⟨(labelPoint (m x)).app d k, (G.map x y).app d f⟩) v
    rw [lact_comp, lact_comp, lact_labelPoint, lact_labelPoint]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hm x y) d) ⟨f, v⟩).symm

/-- An edge between two vertices of a sharp mapping space given by a marked cylinder. -/
private theorem nonempty_edge_of_cylinder {x : labelCategory val} {a b : (x ⟶[SSet.{u}] x) _⦋0⦌}
    (H : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ labelValue x ⟶ labelValue x)
    (ha : ∀ (d : SimplexCategoryᵒᵖ) (v : (labelValue x).obj.obj d),
      H.hom.app d ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        (𝟙_ SSet.{u}) ⟶ Δ[1]).app d PUnit.unit, v⟩ =
        lact (((SSet.unitHomEquiv _).symm a).app d PUnit.unit) v)
    (hb : ∀ (d : SimplexCategoryᵒᵖ) (v : (labelValue x).obj.obj d),
      H.hom.app d ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 1) :
        (𝟙_ SSet.{u}) ⟶ Δ[1]).app d PUnit.unit, v⟩ =
        lact (((SSet.unitHomEquiv _).symm b).app d PUnit.unit) v) :
    Nonempty (Edge a b) := by
  let h : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] x) := labelHom H
  have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (𝟙_ SSet.{u}) ⟶ Δ[1]) ≫ h =
      (SSet.unitHomEquiv _).symm a := by
    apply hom_ext_lact
    rintro d ⟨⟩ v
    exact (lact_labelHom H _ v).trans (ha d v)
  have h₁ : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (𝟙_ SSet.{u}) ⟶ Δ[1]) ≫ h =
      (SSet.unitHomEquiv _).symm b := by
    apply hom_ext_lact
    rintro d ⟨⟩ v
    exact (lact_labelHom H _ v).trans (hb d v)
  have e₀ : h.app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
    have := congrArg (SSet.unitHomEquiv _) h₀
    rw [Equiv.apply_symm_apply] at this
    exact this
  have e₁ : h.app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
    have := congrArg (SSet.unitHomEquiv _) h₁
    rw [Equiv.apply_symm_apply] at this
    exact this
  subst e₀ e₁
  refine ⟨((Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).map h).ofEq
    (congrArg (h.app _) ?_) (congrArg (h.app _) ?_)⟩
  · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) = _
    rw [Category.comp_id, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  · change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u})) = _
    rw [Category.comp_id, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]

set_option backward.isDefEq.respectTransparency false in
/-- The marked cylinder given by a cylinder whose ends are marked maps and whose vertical edges
are equivalences. -/
private theorem exists_markedCylinder {C : SSet.{u}} [C.Quasicategory] (r : C ⟶ C)
    (H : C ⊗ (Δ[1] : SSet.{u}) ⟶ C) (h₀ : SSet.ι₀ ≫ H = r) (h₁ : SSet.ι₁ ≫ H = 𝟙 C)
    (hr : ∀ e, IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) e →
      IsCartesianEdge (stdSimplex.isTerminalObj₀.from C) (e ≫ r))
    (hv : ∀ x : C _⦋0⦌, IsCartesianEdge (stdSimplex.isTerminalObj₀.from C)
      (lift (SSet.const x) (𝟙 _) ≫ H)) :
    ∃ H' : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ (MarkedSSet.naturalOverPoint C).left ⟶
        (MarkedSSet.naturalOverPoint C).left,
      ∀ (d : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj d) (v : C.obj d),
        H'.hom.app d ⟨t, v⟩ = H.app d ⟨v, t⟩ := by
  have hp := MarkedSSet.isCartesianFibration_toPoint C
  have hM : MarkedSSet.IsMarkedTensorHom (MarkedSSet.natural _ hp)
      (MarkedSSet.sharp.obj Δ[1]) (MarkedSSet.natural _ hp) H := by
    apply (MarkedSSet.isMarkedTensorHom_natural_sharpInterval_iff hp hp H).2
    refine ⟨fun t e he ↦ ?_, hv⟩
    have hLift : lift e (SSet.const t) = e ≫ lift (𝟙 C) (SSet.const t) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [hLift, Category.assoc]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · change IsCartesianEdge _ (e ≫ SSet.ι₀ ≫ H)
      rw [h₀]
      exact hr e he
    · change IsCartesianEdge _ (e ≫ SSet.ι₁ ≫ H)
      rw [h₁, Category.comp_id]
      exact he
  exact ⟨(β_ _ _).hom ≫ MarkedSSet.tensorHomOfIsMarked H hM, fun _ _ _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The vertex given by a marked map between naturally marked quasicategories is invertible up to
homotopy if the map is a categorical equivalence. -/
theorem isHomotopyInvertible_labelPoint {x y : labelCategory val}
    (hx : (labelValue x).IsNaturallyMarked) (hy : (labelValue y).IsNaturallyMarked)
    (m : labelValue y ⟶ labelValue x) (hm : SimplicialMap.IsCategoricalEquivalence m.hom) :
    IsHomotopyInvertible ((labelPoint m).app (op ⦋0⦌) PUnit.unit) := by
  obtain ⟨r, Hx, Hy, h⟩ : ∃ (r : labelValue x ⟶ labelValue y)
      (Hx : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ labelValue x ⟶ labelValue x)
      (Hy : MarkedSSet.sharp.obj (Δ[1] : SSet.{u}) ⊗ labelValue y ⟶ labelValue y),
      (∀ d v, Hx.hom.app d ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        (𝟙_ SSet.{u}) ⟶ Δ[1]).app d PUnit.unit, v⟩ = m.hom.app d (r.hom.app d v)) ∧
      (∀ d v, Hx.hom.app d ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 1) :
        (𝟙_ SSet.{u}) ⟶ Δ[1]).app d PUnit.unit, v⟩ = v) ∧
      (∀ d v, Hy.hom.app d ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        (𝟙_ SSet.{u}) ⟶ Δ[1]).app d PUnit.unit, v⟩ = r.hom.app d (m.hom.app d v)) ∧
      (∀ d v, Hy.hom.app d ⟨(SSet.const (stdSimplex.obj₀Equiv.symm 1) :
        (𝟙_ SSet.{u}) ⟶ Δ[1]).app d PUnit.unit, v⟩ = v) := by
    revert m
    generalize labelValue x = X at hx ⊢
    generalize labelValue y = Y at hy ⊢
    obtain ⟨C, hC, rfl⟩ := hx
    obtain ⟨D, hD, rfl⟩ := hy
    intro m hm
    let q := stdSimplex.isTerminalObj₀.from C
    let mh : D ⟶ C := m.hom
    have hmq : mh ≫ q = stdSimplex.isTerminalObj₀.from D := stdSimplex.isTerminalObj₀.hom_ext _ _
    have hD' : IsCartesianFibration (mh ≫ q) := by
      rw [hmq]
      exact MarkedSSet.isCartesianFibration_toPoint D
    obtain ⟨r, -, hr, ⟨HD, hD₀, hD₁, -, hDv⟩, ⟨HC, hC₀, hC₁, -, hCv⟩⟩ :=
      exists_cartesianHomotopyInverse_of_isTerminal stdSimplex.isTerminalObj₀ mh q hD'
        (MarkedSSet.isCartesianFibration_toPoint C) hm
    rw [hmq] at hr hDv
    obtain ⟨HD', hHD⟩ := exists_markedCylinder (mh ≫ r) HD hD₀ hD₁
      (fun e he ↦ hr _ (m.map_mem he)) hDv
    obtain ⟨HC', hHC⟩ := exists_markedCylinder (r ≫ mh) HC hC₀ hC₁
      (fun e he ↦ m.map_mem (hr e he)) hCv
    refine ⟨⟨r, fun {e} he ↦ hr e he⟩, HC', HD', fun d v ↦ ?_, fun d v ↦ ?_, fun d v ↦ ?_,
      fun d v ↦ ?_⟩
    · exact (hHC _ _ _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hC₀ d) v)
    · exact (hHC _ _ _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hC₁ d) v)
    · exact (hHD _ _ _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hD₀ d) v)
    · exact (hHD _ _ _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hD₁ d) v)
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := h
  have hcomp {x y : labelCategory val} (m : labelValue y ⟶ labelValue x)
      (r : labelValue x ⟶ labelValue y) (d : SimplexCategoryᵒᵖ) (v : (labelValue x).obj.obj d) :
      lact (((SSet.unitHomEquiv _).symm ((eComp SSet.{u} x y x).app (op ⦋0⦌)
        ((labelPoint m).app (op ⦋0⦌) PUnit.unit, (labelPoint r).app (op ⦋0⦌) PUnit.unit))).app d
          PUnit.unit) v = m.hom.app d (r.hom.app d v) := by
    let φ : 𝟙_ SSet.{u} ⟶ (x ⟶[SSet.{u}] x) :=
      (λ_ _).inv ≫ (labelPoint m ⊗ₘ labelPoint r) ≫ eComp SSet.{u} x y x
    have hφ : (SSet.unitHomEquiv _).symm ((eComp SSet.{u} x y x).app (op ⦋0⦌)
        ((labelPoint m).app (op ⦋0⦌) PUnit.unit, (labelPoint r).app (op ⦋0⦌) PUnit.unit)) = φ :=
      (SSet.unitHomEquiv _).symm_apply_apply φ
    rw [hφ]
    exact (lact_comp _ _ v).trans ((lact_labelPoint m _ _).trans
      (congrArg _ (lact_labelPoint r _ v)))
  have hid {x : labelCategory val} (d : SimplexCategoryᵒᵖ) (v : (labelValue x).obj.obj d) :
      lact (((SSet.unitHomEquiv _).symm ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit)).app d
        PUnit.unit) v = v := by
    have hφ : (SSet.unitHomEquiv _).symm ((eId SSet.{u} x).app (op ⦋0⦌) PUnit.unit) =
      eId SSet.{u} x := (SSet.unitHomEquiv _).symm_apply_apply (eId SSet.{u} x)
    rw [hφ]
    exact lact_id x v
  exact ⟨(labelPoint r).app (op ⦋0⦌) PUnit.unit,
    nonempty_edge_of_cylinder Hx (fun d v ↦ (hx₀ d v).trans (hcomp m r d v).symm)
      (fun d v ↦ (hx₁ d v).trans (hid d v).symm),
    nonempty_edge_of_cylinder Hy (fun d v ↦ (hy₀ d v).trans (hcomp r m d v).symm)
      (fun d v ↦ (hy₁ d v).trans (hid d v).symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two functors to a category of naturally marked quasicategories induce homotopic maps on
coherent nerves if their values are related by categorical equivalences compatible with the
actions. -/
theorem areHomotopic_nerve_of_labelMaps (hval : ∀ t, (val t).IsNaturallyMarked)
    (F G : B ⟶ labelCategory val)
    (m : ∀ b : B, labelValue (G.obj b) ⟶ labelValue (F.obj b))
    (hm : ∀ x y : B, G.map x y ▷ (labelValue (G.obj y)).obj ≫
        labelEval (G.obj x) (G.obj y) ≫ (m x).hom =
      (F.map x y ⊗ₘ (m y).hom) ≫ labelEval (F.obj x) (F.obj y))
    (he : ∀ b, SimplicialMap.IsCategoricalEquivalence (m b).hom) :
    AreHomotopic (simplicialNerveFunctor.map F) (simplicialNerveFunctor.map G) :=
  areHomotopic_nerve_of_enrichedTransformation (labelCategory_kanComplex hval) F G
    (labelTransformation F G m hm) fun b ↦
      isHomotopyInvertible_labelPoint (hval _) (hval _) (m b) (he b)

/-- Objects of `labelCategory val` with categorically equivalent values are equivalent vertices of
the coherent nerve. -/
theorem nonempty_iso_of_labelMap {x y : labelCategory val}
    (hx : (labelValue x).IsNaturallyMarked) (hy : (labelValue y).IsNaturallyMarked)
    (m : labelValue y ⟶ labelValue x) (hm : SimplicialMap.IsCategoricalEquivalence m.hom) :
    Nonempty (HomotopyCategory.mk ((coherentNerveVertexEquiv (labelCategory val)).symm x) ≅
      HomotopyCategory.mk ((coherentNerveVertexEquiv (labelCategory val)).symm y)) := by
  let e := (coherentNerveEdgeEquiv x y).symm ((labelPoint m).app (op ⦋0⦌) PUnit.unit)
  have h := isIso_homMk_of_isHomotopyInvertible e (by
    rw [Equiv.apply_symm_apply]
    exact isHomotopyInvertible_labelPoint hx hy m hm)
  have hs (i : Fin 2) : (simplicialNerveFunctor.obj (labelCategory val)).δ i
      (SSet.yonedaEquiv e.val) = SSet.yonedaEquiv (stdSimplex.δ i ≫ e.val) :=
    SSet.yonedaEquiv_naturality _ _
  have h₀ := (hs 1).trans ((Equiv.eq_symm_apply _).2 e.property.1)
  have h₁ := (hs 0).trans ((Equiv.eq_symm_apply _).2 e.property.2)
  rw [← h₀, ← h₁]
  exact ⟨asIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv e.val)))⟩

end Transformations

end

end HigherToposTheory
