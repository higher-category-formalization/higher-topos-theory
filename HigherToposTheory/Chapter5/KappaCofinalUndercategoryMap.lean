module

public import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import LeanFormalizations.Quasicategories.FinalObjects

/-!
# κ-cofinality on undercategories

[HTT Lemma 5.4.6.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=464)
(April 2017, printed p. 446). The canonical iterated undercategory isomorphisms
identify the actual map on a κ-small test diagram with postcomposition on its
join transpose. Restricting this joined diagram to the weakly contractible
test shape gives trivial Kan fibrations on both sides. A source vertex lifts
along the left restriction, and the edge witnessing weak cofinality downstairs
lifts along the right restriction with both endpoints prescribed.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- Restriction to the right factor of the join commutes with postcomposition. -/
theorem simplicialUndercategoryJoinRightRestrict_commSq {K T I J : SSet.{u}}
    (q : simplicialJoin K T ⟶ I) {r : T ⟶ I} (hr : simplicialJoinInr K T ≫ q = r)
    (f : I ⟶ J) :
    CommSq (simplicialUndercategoryPostcomp q f)
      (simplicialUndercategoryJoinRightRestrict q hr)
      (simplicialUndercategoryJoinRightRestrict (q ≫ f)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hr)))
      (simplicialUndercategoryPostcomp r f) := by
  constructor
  unfold simplicialUndercategoryJoinRightRestrict simplicialUndercategoryPostcomp
  rw [simplicialUndercategoryChange_comp, simplicialUndercategoryChange_comp]
  simp only [Category.comp_id, Category.id_comp]

/-- The target iterated undercategory is the undercategory of the original
join transpose postcomposed with the original map. -/
def simplicialUndercategoryIteratedPostcompIso {K T I J : SSet.{u}}
    {p : K ⟶ I} (t : T ⟶ simplicialUndercategory p) (f : I ⟶ J) :
    simplicialUndercategory (t ≫ simplicialUndercategoryPostcomp p f) ≅
      simplicialUndercategory ((simplicialUndercategoryHomEquiv p T t).val ≫ f) :=
  simplicialUndercategoryIteratedIso (t ≫ simplicialUndercategoryPostcomp p f) ≪≫
    eqToIso (congrArg simplicialUndercategory (simplicialUndercategoryHomEquiv_postcomp p f t))

private theorem undercategoryHomEquiv_comp_eqToHom {A C Z : SSet.{u}} {q q' : A ⟶ C}
    (h : q = q') (g : Z ⟶ simplicialUndercategory q) :
    (simplicialUndercategoryHomEquiv q' Z
      (g ≫ eqToHom (congrArg simplicialUndercategory h))).val =
      (simplicialUndercategoryHomEquiv q Z g).val := by
  subst q'
  simp

/-- The canonical iterated undercategory comparisons intertwine the actual
iterated map and the actual postcomposition map on the joined diagram. -/
theorem simplicialUndercategoryIteratedIso_postcomp {K T I J : SSet.{u}}
    {p : K ⟶ I} (t : T ⟶ simplicialUndercategory p) (f : I ⟶ J) :
    CommSq (simplicialUndercategoryPostcomp t (simplicialUndercategoryPostcomp p f))
      (simplicialUndercategoryIteratedIso t).hom
      (simplicialUndercategoryIteratedPostcompIso t f).hom
      (simplicialUndercategoryPostcomp (simplicialUndercategoryHomEquiv p T t).val f) := by
  constructor
  apply (simplicialUndercategoryHomEquiv _ (simplicialUndercategory t)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryIteratedPostcompIso, Iso.trans_hom, ← Category.assoc,
    eqToIso.hom,
    undercategoryHomEquiv_comp_eqToHom (simplicialUndercategoryHomEquiv_postcomp p f t),
    simplicialUndercategoryHomEquiv_comp_iteratedIso_hom]
  let Z := simplicialUndercategory t
  have h := simplicialUndercategoryHomEquiv_postcomp t (simplicialUndercategoryPostcomp p f) (𝟙 Z)
  have he := simplicialUndercategoryHomEquiv_comp_iteratedIso_hom t (𝟙 Z)
  rw [Category.id_comp] at h he
  rw [h, simplicialUndercategoryHomEquiv_postcomp, simplicialUndercategoryHomEquiv_postcomp,
    he]
  exact (Category.assoc _ _ _).symm

/-- Lift the given edge through a trivial Kan fibration with its two prescribed
vertices. The last equality specifies its image as a simplex. -/
theorem exists_edge_lift_of_trivialKanFibrations {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : trivialKanFibrations g) (x z : X _⦋0⦌)
    (e : Y.Edge (g.app (op ⦋0⦌) x) (g.app (op ⦋0⦌) z)) :
    ∃ e' : X.Edge x z, g.app (op ⦋1⦌) e'.edge = e.edge := by
  let vx : (Δ[0] : SSet.{u}) ⟶ X := yonedaEquiv.symm x
  let vz : (Δ[0] : SSet.{u}) ⟶ X := yonedaEquiv.symm z
  let b := LeanFormalizations.Quasicategories.boundaryOneOfVertices x z
  have face (i : Fin 2) : boundary.ι i ≫ b = if i = 0 then vz else vx := by
    simpa only [vx, vz, Equiv.apply_symm_apply] using
      LeanFormalizations.Quasicategories.boundaryOneOfVertices_face vx vz i
  let sq : CommSq b (boundary 1).ι g (yonedaEquiv.symm e.edge) := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, face, ← Category.assoc, boundary.ι_ι]
    fin_cases i
    · change (if (0 : Fin 2) = 0 then vz else vx) ≫ g =
        stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge
      rw [ite_eq_left rfl, e.δ_zero_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp]
    · change (if (1 : Fin 2) = 0 then vz else vx) ≫ g =
        stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge
      rw [ite_eq_right (by decide), e.δ_one_yonedaEquiv_symm, ← SSet.yonedaEquiv_symm_comp]⟩
  let : HasLiftingProperty (boundary 1).ι g := (trivialKanFibrations_iff _).1 hg 1
  refine ⟨Edge.mk (yonedaEquiv sq.lift) ?_ ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left,
      face, ite_eq_right (by decide)]
    exact Equiv.apply_symm_apply _ _
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left,
      face, ite_eq_left rfl]
    exact Equiv.apply_symm_apply _ _
  · change g.app (op ⦋1⦌) (yonedaEquiv sq.lift) = e.edge
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- Weak cofinality lifts across a square with trivial Kan fibrations as its
vertical maps. The edge downstairs is the image of the constructed edge. -/
theorem isWeaklyCofinal_of_trivialKanFibrations_square {A B C D : SSet.{u}}
    {f : A ⟶ B} {a : A ⟶ C} {b : B ⟶ D} {g : C ⟶ D}
    (sq : CommSq f a b g) (ha : trivialKanFibrations a) (hb : trivialKanFibrations b)
    (hg : IsWeaklyCofinal g) : IsWeaklyCofinal f := by
  intro y
  obtain ⟨z, ⟨e⟩⟩ := hg (b.app (op ⦋0⦌) y)
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations ha
  let x := s.app (op ⦋0⦌) z
  have hx : a.app (op ⦋0⦌) x = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) z
  have hz : g.app (op ⦋0⦌) z = b.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) := by
    rw [← hx]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) x).symm
  obtain ⟨e', _⟩ := exists_edge_lift_of_trivialKanFibrations hb y (f.app (op ⦋0⦌) x)
    (e.ofEq rfl hz)
  exact ⟨x, ⟨e'⟩⟩

/-- The cofinality assertion of HTT Lemma 5.4.6.4 only uses the quasicategory
hypotheses on the two ambient simplicial sets. -/
theorem IsKappaCofinal.simplicialUndercategoryPostcomp {K I J : SSet.{u}}
    [I.Quasicategory] [J.Quasicategory] {κ : Cardinal.{v}} {f : I ⟶ J}
    (hf : IsKappaCofinal f κ) (p : K ⟶ I) :
    IsKappaCofinal (HigherToposTheory.simplicialUndercategoryPostcomp p f) κ := by
  intro T hsmall hT t
  let q := (simplicialUndercategoryHomEquiv p T t).val
  let r := t ≫ simplicialUndercategoryProjection p
  have hr : simplicialJoinInr K T ≫ q = r := simplicialJoinInr_comp_undercategoryTranspose t
  have hrf : simplicialJoinInr K T ≫ (q ≫ f) = r ≫ f :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hr)
  have sq := (simplicialUndercategoryIteratedIso_postcomp t f).vert_comp
    (simplicialUndercategoryJoinRightRestrict_commSq q hr f)
  exact isWeaklyCofinal_of_trivialKanFibrations_square sq
    (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
      (trivialKanFibrations_simplicialUndercategoryJoinRightRestrict q hr hT))
    (trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
      (trivialKanFibrations_simplicialUndercategoryJoinRightRestrict (q ≫ f) hrf hT))
    (hf hsmall hT r)

/-- HTT Lemma 5.4.6.4 with the two printed cardinal roles. The τ-smallness
hypothesis also ensures that both undercategories are τ-filtered by
`IsKappaFiltered.simplicialUndercategory` (HTT Lemma 5.3.1.21). -/
theorem kappaCofinal_simplicialUndercategoryPostcomp {K I J : SSet.{u}}
    {κ : Cardinal.{v}} {τ : Cardinal.{w}} (_hκ : κ.IsRegular) (_hτ : τ.IsRegular)
    (hI : IsKappaFiltered I τ) (hJ : IsKappaFiltered J τ) {f : I ⟶ J}
    (hf : IsKappaCofinal f κ) (p : K ⟶ I) (_hK : HasCardinalLT K.N τ) :
    IsKappaCofinal (simplicialUndercategoryPostcomp p f) κ := by
  let : I.Quasicategory := hI.1
  let : J.Quasicategory := hJ.1
  exact hf.simplicialUndercategoryPostcomp p

end

end HigherToposTheory
