import ThirteenBridge
import ThirteenComplete

theorem SunThirteen.cover : SunRows.Cover 13 :=
  SunThirteen.cover_of_complete SunThirteen.complete

#print axioms SunThirteen.cover
